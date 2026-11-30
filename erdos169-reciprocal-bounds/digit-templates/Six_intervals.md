# A sharp bound for six intervals with a parity choice

Divide the representatives of an odd residue ring into six intervals by the label floor(6x/B), where 0 ≤ x < B. Each interval has one label for even x and another for odd x. A mask chooses some of these 12 labels. Call it admissible if every five consecutive modular progression values in its selected classes are the representatives of an ordinary arithmetic progression.

**Theorem.** For every odd B > 630, at most seven labels can be selected by an admissible mask. Seven are attainable. Hence the largest attainable limiting density in this family is 7/12. The mask can be chosen separately for every B.

For the lower bound take both parities in the first three intervals and the even representatives in the fourth. The span is strictly less than 2B/3. If a modular progression has two distinct kinds of signed increments, they are d and d−B, both of magnitude less than 2B/3 and greater than B/3. Reverse the progression so d>B/2. Its signs alternate since two increments of the same sign exceed the span. The two endpoints of the two positive steps lie in the fourth interval. Their difference is 2d−B, odd, while both endpoints must be even. This contradiction proves admissibility.

For the upper bound examine B₀=21. Enumerate a,d ∈ {1,…,20}. Retain every progression whose five representatives avoid the six interval boundaries and whose four ordinary differences are unequal to one another in at least one pair. Record the set of occupied interval-parity labels. There are 37 distinct supports. Every one of the 495 eight-label masks contains one of these supports. The independently executable enumeration is in check_templates.py.

Each recorded obstruction works for every odd B>630. Round aB/21 and dB/21 to the nearest integers of the same parities as a and d, respectively. Errors are at most one each. At times 0 through 4 the error compared to the scaled unwrapped value is at most five. Every selected term at modulus 21 is at normalized distance at least 1/(6·21) from every interval boundary, including the wrap boundary. Since B/(6·21)>5, the six-interval labels and all wrap counts are preserved. The parities of the representatives are also preserved because both moduli are odd. Both signed increments still occur. Every mask containing that support is therefore inadmissible at B.

The theorem identifies the exact capacity of this family of digit masks. It makes no global assertion about all possible digit sets.
