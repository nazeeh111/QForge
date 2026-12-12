// Exhaustive second check for Q2.23 atan. This program knows nothing about
// curvature bounds or the compiler. It tests the integer increment itself.
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using I = std::int64_t;
using W = __int128_t;
constexpr I D = I(1) << 60;
constexpr I S = I(1) << 23;
constexpr I N = 4*S;

// Taylor to degree 17 at zero. Coefficients truncate toward zero, costing
// < 1 integer unit each. Each Horner product costs < 1 more. On [-1,1]
// the Taylor remainder is at most 1/18!, less than 181 units of 2^-60.
// 18 + 17 + 181 < 256. All intermediate magnitudes are below 3D.
constexpr I slack = 256;
constexpr auto coefficients() {
    std::array<I,18> a{};
    I f = 1;
    for (int j=0; j<18; ++j) {
        if (j) f *= j;
        a[j] = ((j/2)%2 ? -1 : 1)*(D/f);
    }
    return a;
}
constexpr auto coef = coefficients();
static_assert(W(181)*6402373705728000LL > D);

W residual(I a, I x, bool lower) {
    if (a < -D || a > D) throw std::runtime_error("angle outside increasing branch");
    I sn=0, cs=0;
    // Evaluate sine and cosine simultaneously, skipping exact zero terms.
    for (int j=17; j>=0; --j) {
        sn = W(sn)*a/D + (j%2 ? coef[j] : 0);
        cs = W(cs)*a/D + (j%2 ? 0 : coef[j]);
    }
    W center = W(S)*sn - W(x)*cs;
    return (lower ? -center : center) - W(slack)*(S+std::abs(x));
}

#include "atan_replay.hpp"

int main() try {
    int d,p,g,folded;
    I eps;
    if (!(std::cin >> d >> p >> g >> eps >> folded) || d<11 || d>23 || p<1 || p>g || g>32 ||
        (folded!=0 && folded!=1) || eps<0 || eps>D/8000000) throw std::runtime_error("expected Q2.23 example");
    const I len=I(1)<<d, stride=I(1)<<g, denom=I(1)<<p;
    std::vector<std::pair<I,I>> table((N/len)>>folded);
    for (auto& [c,b] : table) {
        if (!(std::cin >> c >> b) || c<0 || c>=N*denom || b<0 || b>stride)
            throw std::runtime_error("malformed coefficients");
        if (c>=2*S*denom) c -= N*denom;
    }
    unsigned width,count;
    if (!(std::cin >> width >> count) || width<50 || width>178 || count>1000000)
        throw std::runtime_error("program dimensions");
    auto program = packed::read(width,count);
    std::vector<I> values;
    if (count) values.reserve(2*S+1);
    std::string extra;
    if (std::cin >> extra) throw std::runtime_error("coefficient count");
    W closest = W(D)*S;
    I worst=0, out=0, near=0;
    double maximum=-1;
    for (I x=-S; x<=S; ++x) {
        I raw = folded ? std::abs(x) : (x<0 ? x+N : x);
        auto [c,b] = table.at(raw/len);
        I num=c*(stride/denom)+(raw%len)*b;
        // Signed C++ quotient truncates toward zero. Correct it to floor.
        I z=num/stride - (num%stride<0);
        if (folded && x<0) z=-z;
        if (count) values.push_back(z);
        if (z < -S || z > S) throw std::runtime_error("range");
        I y=z*(D/S);
        W a=residual(y-eps,x,true), bnd=residual(y+eps,x,false);
        if (a<0 || bnd<0)
            throw std::runtime_error("uncertified input "+std::to_string(x));
        if (std::min(a,bnd)<closest) { closest=std::min(a,bnd); near=x; }
        // Informational only. This value is never used for an inequality.
        double observed=std::abs(std::atan(double(x)/S)-double(z)/S);
        if (observed>maximum) { maximum=observed; worst=x; out=z; }
    }
    if (count) packed::check(values,width,program);
    std::cout.precision(17);
    std::cout << "{\"signed_inputs\":" << 2*S+1
              << ",\"replayed_macros\":" << count
              << ",\"accumulators_per_input\":" << int(count!=0)
              << ",\"tested_radius_units_2^-60\":" << eps
              << ",\"minimum_residual_units_2^-60\":" << I(closest/S)
              << ",\"minimum_margin_at\":" << near
              << ",\"estimated_max_error\":" << maximum
              << ",\"estimated_worst_x\":" << worst
              << ",\"estimated_worst_z\":" << out << "}\n";
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
