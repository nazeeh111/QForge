// Independent integer interval check of the released Q2.23 approximation.
// Build with a C++17 compiler supporting unsigned __int128. No fast-math.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using I = int64_t;
using Wide = __int128_t;
constexpr I D = I(1) << 60;
constexpr I S = I(1) << 23;
constexpr I E = D / 8000000;  // round tolerance *down*
constexpr I halfPiLo = 1811004864519280710LL;  // verified by grid.py
constexpr I halfPiHi = halfPiLo + 1;

struct Interval { I lo, hi; };

// Alternating sine series at a nonnegative dyadic x = a/D, x <= 2.
// Degree 23 gives a lower bound, degree 25 an upper bound. Compute
// enclosures by rounding each positive multiplication outward before dividing.
Interval sine(I a) {
    if (a < 0 || a > 2*D) throw std::runtime_error("sine range");
    Wide sq = Wide(a)*a;
    I u = sq / D, v = (sq+D-1) / D;
    I l = a, h = a, lo = a, hi = a;
    for (int j = 1; j <= 12; ++j) {
        I k = 2*j*(2*j+1);
        l = (Wide(l)*u / D) / k;
        h = ((Wide(h)*v+D-1) / D + k-1) / k;
        if (j & 1) {
            lo -= h;
            hi -= l;
        } else {
            if (j < 12) lo += l;
            hi += h;
        }
    }
    return {lo,hi};
}

struct Leaf { I begin, end, base, k, l, shift; };

I evaluate(const Leaf& p, I x, const std::array<I,512>& square) {
    I low = x & ((1<<22)-1);
    I rot = ((low << p.shift) | (low >> (22-p.shift))) & ((1<<22)-1);
    I off = rot & 65535;
    I d = ((off>>6)&511) ^ ((off>>15) ? 0 : 511);
    I sq = square[d], c = 2*sq;
    for (int j = 0; j < 8; ++j) {
        I term = sq >> (7-j);
        c += (p.l>>j & 1) ? (4<<j)-1-term : term;
    }
    I m = 4*off;
    for (int j=0; j<15; ++j) {
        I term = j==14 ? 2*off : off >> (13-j);
        m += (p.k>>j & 1) ? term : -term;
    }
    return std::max<I>(0,16*x + p.base + c + m - 1024) >> 4;
}

int main(int argc, char** argv) try {
    if (argc != 3 && argc != 4) throw std::runtime_error("expected tables and output file");
    // A sensitivity check may tighten the radius, never loosen the problem.
    I eps = E;
    if (argc == 4) {
        const std::string arg(argv[3]);
        std::size_t consumed;
        eps = std::stoll(arg, &consumed);
        if (consumed != arg.size() || eps < 0 || eps > E)
            throw std::runtime_error("invalid test radius");
    }
    std::ifstream in(argv[1]);
    std::ofstream out(argv[2], std::ios::binary);
    std::array<I,512> sq;
    for (auto& v : sq)
        if (!(in>>v) || v<0 || v>=512) throw std::runtime_error("square entry");
    std::vector<Leaf> leaves;
    Leaf p;
    I next = 0;
    while (in >> p.begin >> p.end >> p.base >> p.k >> p.l >> p.shift) {
        if (p.begin!=next || p.end<=next || p.end>S || p.shift<0 || p.shift>22 ||
            p.k<0 || p.k>=32768 || p.l<0 || p.l>255 || p.base<0 || p.base>16*S)
            throw std::runtime_error("leaf");
        next=p.end;
        leaves.push_back(p);
    }
    if (next!=S) throw std::runtime_error("incomplete coverage");
    size_t i=0;
    double worst=-1;
    I worstAt=-1, margin=D, nearest=-1, worstZ=-1;
    for (I x=0; x<=S; ++x) {
        if (x<S && x>=leaves.at(i).end) ++i;
        I z = x==S ? 13176795 : evaluate(leaves.at(i),x,sq);
        if (z<0 || z>=2*S || (x==0 && z!=0)) throw std::runtime_error("range");
        I a=z*(D/S)-eps, b=z*(D/S)+eps, target=x*(D/S);
        if (a>halfPiLo) throw std::runtime_error("lower endpoint out of range");
        I below = a<=0 ? D : target-sine(a).hi;
        I above = b>=halfPiHi ? D : sine(b).lo-target;
        if (below<0 || above<0)
            throw std::runtime_error("certificate failed at input "+std::to_string(x));
        if (std::min(below,above)<margin) {
            margin=std::min(below,above);
            nearest=x;
        }
        // The floating estimate is descriptive only. It never decides acceptance.
        double error = std::abs(std::asin(double(x)/S) - double(z)/S);
        if (error>worst) { worst=error; worstAt=x; worstZ=z; }
        for (int j=0; j<4; ++j) out.put(char((z>>(8*j))&255));
    }
    out.close();
    if (!out) throw std::runtime_error("write");
    std::cout.precision(17);
    std::cout << "{\"positive_including_zero\":" << S+1
              << ",\"signed_by_oddness\":" << 2*S+1
              << ",\"leaf_records\":" << leaves.size()
              << ",\"sine_margin_units_2^-60\":" << margin
              << ",\"minimum_margin_at\":" << nearest
              << ",\"estimated_max_error\":" << worst
              << ",\"estimated_worst_x\":" << worstAt
              << ",\"estimated_worst_z\":" << worstZ;
    if (argc == 4) std::cout << ",\"tested_radius_units_2^-60\":" << eps;
    std::cout << "}\n";
} catch (const std::exception& e) {
    std::cerr << e.what() << "\n";
    return 1;
}
