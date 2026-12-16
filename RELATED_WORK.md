# Problem setting and related work

The risk here is a worst-case probability of error over a class with
a **known positive minimum gap**. The budget is fixed, sampling is adaptive,
the means need not lie in a common bounded interval, and a recommendation is
mandatory. An exponent for each fixed instance and an exponent for the supremum
of the risks have different quantifiers.

- [Komiyama, Tsuchiya and Honda, *Minimax Optimal Algorithms for Fixed-Budget Best Arm Identification*](https://arxiv.org/abs/2206.04646)
  study minimax rates through a multistage optimization and delayed optimal
  tracking. The question in the present notes fixes one gap-separated Gaussian
  class and asks for an explicit constant.
- [Kato, *Worst-Case Optimal Multi-Armed Gaussian Best Arm Identification with a Fixed Budget*](https://arxiv.org/pdf/2310.19788#page=5)
  introduces asymptotically invariant strategies in Definition 3.2. The policy
  class in these notes allows limiting allocations to depend on the instance.
  Rate comparisons require checking both the strategy class and the parameter set.
- [Qin, *Open Problem: Optimal Best Arm Identification with Fixed-Budget*](https://proceedings.mlr.press/v178/open-problem-qin22a.html)
  and [Goldberger, *Fundamental Limitations of Fixed-Budget Best-Arm Identification*](https://arxiv.org/abs/2607.11635)
  address instance-wise optimality and the static oracle. A minimax bound
  over $\Theta_\Delta$ does not furnish a simultaneous oracle guarantee for
  every instance.
- [Vijayan, *Towards minimax optimal algorithms for Active Simple Hypothesis Testing*](https://arxiv.org/abs/2504.19014)
  gives a game-theoretic treatment of simple hypotheses. A finite set with
  one instance for each label is a useful comparison here. A Gaussian best-arm
  label can correspond to a continuum of mean vectors.

These references give context for the models and quantifiers. They do not
establish novelty, priority or independent validation of the manuscript results.
