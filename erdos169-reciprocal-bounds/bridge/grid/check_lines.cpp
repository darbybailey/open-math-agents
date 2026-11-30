#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

// Exact maximum weight of a four-term-progression-free subset of an interval.
class LineSearch {
    using Mask = std::uint64_t;
    std::vector<int> weight;
    std::int64_t best = 0;

    void search(Mask chosen, Mask available, std::int64_t value, std::int64_t remaining) {
        if (value + remaining <= best || available == 0) {
            best = std::max(best, value);
            return;
        }
        int j = std::countr_zero(available);
        Mask bit = Mask(1) << j;
        Mask rest = available ^ bit;
        remaining -= weight[j];
        Mask after = rest;
        std::int64_t possible = remaining;
        for (int d = 1; j >= 2*d && j+d < int(weight.size()); ++d) {
            Mask endpoint = Mask(1) << (j+d);
            if ((chosen & (Mask(1) << (j-d))) && (chosen & (Mask(1) << (j-2*d))) && (after & endpoint)) {
                after ^= endpoint;
                possible -= weight[j+d];
            }
        }
        search(chosen | bit, after, value + weight[j], possible);
        search(chosen, rest, value, remaining);
    }
public:
    explicit LineSearch(std::vector<int> w) : weight(std::move(w)) {}
    std::int64_t run() {
        std::int64_t total = 0;
        for (int v : weight) total += v;
        search(0, (Mask(1) << weight.size()) - 1, 0, total);
        return best;
    }
};

int main() {
    int length;
    while (std::cin >> length) {
        if (length < 1 || length > 34) throw std::invalid_argument("invalid line length");
        std::vector<int> weight(length);
        for (int& v : weight) {
            if (!(std::cin >> v) || v < 0 || v > 1000000) throw std::invalid_argument("invalid weight");
        }
        std::cout << LineSearch(std::move(weight)).run() << '\n';
    }
}
