# Kernel axiom audit

Lean reported dependencies for 12 distinct declarations in 12 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 5.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BoseHubbard.corollary_C_identification` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseHubbard.corollary_C_of_theorem_A` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseHubbard.hard_core_configurations_connected` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseHubbard.remark_2_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseHubbard.remark_2_1_exponential` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseHubbard.remark_2_1_exponential_torus` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseHubbard.remark_2_1_torus` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseHubbard.theorem_A_cauchy_schwarz` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseHubbard.theorem_A_finite_of_theorem_A_prime_finite` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseHubbard.theorem_A_hard_core_and_zero_temperature` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseHubbard.theorem_A_prime_hard_core_and_zero_temperature` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseHubbard.trial_free_energy_bound` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
