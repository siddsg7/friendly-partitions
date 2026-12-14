# Numerical certificate for the paper

The [paper](degree-seven-proof.pdf) presents the contradiction through page 12. Appendices A–C give the analysis and integer checks. To build the PDF from [the source](degree-seven-proof.tex), run `tectonic degree-seven-proof.tex` in this directory.

## Reproduce the certificate

In this directory run `python3 verify.py` with Python 3.10+ and a C++17 compiler named `c++`. Keep Python assertions enabled. No downloads, Python packages or optimizer are required. The C++ binary is built in a temporary directory. The Python and C++ processes exchange signed eight-byte integers in native byte order on the same machine.

- **density.py** checks the elementary Gaussian envelope and 23 initial improvements. The endpoints of the induction are 0 and 1.056.
- **mono_res.py**, **tables.py** and **integrals.cpp** regenerate the directed Gaussian estimates in **edges.txt**. Each line begins with 1,000 times the grid quantile, then 153 upper estimates in units of 10⁻⁸. The order is combinations with replacement of the 17 types specified in Appendix C. The entries precede the deterministic shift, midpoint and chord allowances.
- **certificate.py** verifies the 42,993 edge comparisons. **multipliers.txt** has the grid index in thousandths and the three nonnegative multipliers in ten-millionths. **steps.txt** lists 10,000 times the target and 1,000 times the crossing coefficient in each of the final 56 steps. These files are candidate witnesses subject to the verifier's exact rational inequalities.
- [The local run](../verification/certificate.log) passed. The final weight is 1.501. The central margin exceeds 0.00050 before the fixed error budget and exceeds 0.00039 afterward.

The [formal proof](../lean) is independent of this numerical program. See [verification details](../verification/README.md).
