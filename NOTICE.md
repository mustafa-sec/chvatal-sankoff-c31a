# Attribution and scope of comparison

Václav Chvátal and David Sankoff introduced the random-string longest common subsequence problem in 1975. Vladimír Dančík studied bounds and finite matching methods in his 1994 dissertation. George S. Lueker proved the 0.788071 binary lower bound in 2009. [Chvátal and Sankoff](https://doi.org/10.2307/3212444) · [Dančík](https://www.saske.sk/MI/eng/dancik/thesis/index.html) · [Lueker](https://doi.org/10.1145/1516512.1516519)

George T. Heineman, Chase Miller, Daniel Reichman, Andrew Salls, Gábor Sárközy and Duncan Soiffer reported 0.792665992 in their 2024 preprint. The deterministic certificate in this release exceeds that number by 0.0004248283125. Dmitrii Iukachev's 2026 thesis reports a higher value of 0.7964 from windowed dynamic programming. This release establishes its own bound independently. [Heineman et al.](https://arxiv.org/abs/2407.10925v1) · [Iukachev](https://www.hse.ru/en/edu/vkr/1160598083)

The optimization ledger lists a separate result, marked 0.79970*, from a 2026 Monte Carlo beam-search study by Archivara Agent. Its Hoeffding correction gives a statistical bound with stated failure probability at most 10⁻¹² under the sampling assumptions. The certificate here exhausts all states of a specified policy and proves an inequality for the true expected LCS. [Monte Carlo manuscript](https://github.com/spicylemonade/constant/blob/main/research_paper.tex) · [Comparison ledger](https://github.com/teorth/optimizationproblems/blob/42eb84da5fe389cd8f5a5f2a7e5f797e2bd12f7d/constants/31a.md)

The upper Bellman numerator in this release controls only the restricted frontier machine. An upper bound on the unrestricted binary constant requires a separate argument. The exact value remains open.
