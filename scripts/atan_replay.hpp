// Independent end-to-end debug replay. The proof uses BDD stage equivalence.
// This check ignores all boundaries and tests one accumulator for every input.
#include <algorithm>
#include <string>

namespace packed {
constexpr int words = 64;
using Bits = std::array<std::uint64_t,words>;

struct Op {
    enum Kind { X, CX, CCX, R0, R1, AND, ERASE } kind;
    unsigned i, j, k;
};

std::vector<Op> read(unsigned n, unsigned count) {
    std::vector<Op> result;
    for (unsigned index=0; index<count; ++index) {
        std::string op;
        unsigned i=0, j=0, k=0;
        std::cin >> op;
        Op::Kind kind;
        if (op=="x") {
            std::cin >> k;
            kind=Op::X;
        } else if (op=="cx") {
            std::cin >> i >> k;
            if (i==k) throw std::runtime_error("overlap");
            kind=Op::CX;
        } else {
            std::cin >> i >> j >> k;
            if (i==j || i==k || j==k) throw std::runtime_error("overlap");
            if (op=="ccx") kind=Op::CCX;
            else if (op=="and") kind=Op::AND;
            else if (op=="unand") kind=Op::ERASE;
            else if (op=="r0") kind=Op::R0;
            else if (op=="r1") kind=Op::R1;
            else throw std::runtime_error("unknown operation");
        }
        if (!std::cin || i>=n || j>=n || k>=n) throw std::runtime_error("invalid wire");
        result.push_back({kind,i,j,k});
    }
    return result;
}

void put(std::vector<Bits>& q, int start, I value, int lane) {
    for (int j=0; j<25; ++j)
        q[start+j][lane/64] |= ((std::uint64_t(value)>>j)&1) << (lane%64);
}

void check(const std::vector<I>& table, unsigned n, const std::vector<Op>& ops) {
    std::vector<Bits> q(n), want(n);
    for (size_t base=0; base<table.size(); base+=64*words) {
        std::fill(q.begin(), q.end(), Bits{});
        std::fill(want.begin(), want.end(), Bits{});
        for (int lane=0; lane<64*words; ++lane) {
            size_t h=std::min(base+lane,table.size()-1);
            I x=I(h)-S;
            I b=(I(h)*7919243+8320407) % N;
            put(q,0,b,lane);
            put(q,25,x,lane);
            put(want,0,b+table[h],lane);
            put(want,25,x,lane);
        }
        Bits sign{}, invalid{};
        for (auto op : ops) {
            const auto& a=q[op.i];
            const auto& b=q[op.j];
            auto& t=q[op.k];
            switch (op.kind) {
            case Op::X:
                for (auto& v : t) v=~v;
                break;
            case Op::CX:
                for (int i=0; i<words; ++i) t[i]^=a[i];
                break;
            case Op::CCX:
                for (int i=0; i<words; ++i) t[i]^=a[i]&b[i];
                break;
            case Op::AND:
                for (int i=0; i<words; ++i) {
                    invalid[i]|=t[i];
                    t[i]=a[i]&b[i];
                }
                break;
            case Op::ERASE:
                for (int i=0; i<words; ++i) {
                    invalid[i]|=t[i]^(a[i]&b[i]);
                    t[i]=0;
                }
                break;
            case Op::R0:
                for (int i=0; i<words; ++i) {
                    sign[i]^=a[i]&b[i]&t[i];
                    t[i]^=a[i]&b[i];
                }
                break;
            case Op::R1:
                for (int i=0; i<words; ++i) {
                    t[i]^=a[i]&b[i];
                    sign[i]^=a[i]&b[i]&t[i];
                }
                break;
            }
        }
        if (invalid!=Bits{} || sign!=Bits{} || q!=want)
            throw std::runtime_error("whole-program mismatch in block "+std::to_string(base));
    }
}
} // namespace packed
