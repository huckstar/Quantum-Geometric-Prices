import GeometricPriceLean

/-! Selected types with all their explicit hypotheses. -/
#check GP.Certificate.delta_quarter
#check GP.Cubic.prob_normalized
#check GP.Paths.conditional_groups
#check GP.Moments.uniform_moment_error
#check GP.Comparison.simultaneous
#print axioms GP.Comparison.simultaneous
#check GP.Fibers.layered_bias
#check GP.Covariance.gaussian_bound
#check GP.Guess.convergence
#check GP.OneLayer.fixed_lower
#check GP.OneLayer.slack_zero
#check GP.OneLayer.dimension
#check GP.OneLayer.gate_lower
#print axioms GP.OneLayer.gate_lower
#check GP.OneLayer.optimum
#check GP.OneLayer.no_input
#check GP.Guess.gain
#check GP.Masks.label_convergence
#check GP.Lower.adaptive_common_test
#check GP.Threshold.first_transition

/- Multilayer and adaptive bounds. -/
#check GP.Multi.full_corr
#check GP.Multi.pair_limits
#check GP.Multi.uniform_error
#check GP.Multi.realization
#check GP.Multi.sampler_error
#check GP.Multi.sampler_gain
#check GP.Multi.fixed_lower
#check GP.Multi.dimension
#check GP.Multi.gate_lower
#print axioms GP.Multi.gate_lower
#check GP.Pisier.concentration
#check GP.ListTest.simultaneous
#check GP.ListTest.invariant
#check GP.ListTest.adaptive
#check GP.FiberRows.matching_bound
#check GP.FiberRows.star_residual
#check GP.Greedy.select
#check GP.Raw.budget_bound
#check GP.Raw.adaptive_lower
#check GP.Raw.one_percent
#print axioms GP.Raw.one_percent

/- Adaptive omissions via a sunflower. -/
#check GP.Sunflower.extract
#check GP.FiberRows.petal_bound
#check GP.Quarter.shift
#check GP.Spread.extend
#check GP.Spread.near
#check GP.EventApprox.exists_test
#check GP.Flower.test
#check GP.Flower.cover
#check GP.Flower.large_variance
#check GP.Flower.adaptive_lower
#check GP.Flower.budget_bound
#check GP.Flower.one_percent
#print axioms GP.Flower.one_percent

/-! The first sharp transition for individual coefficient queries. -/
#check GP.Sharp.cost_iff
#check GP.Sharp.attain
#check GP.Sharp.feasible_iff
#check GP.Seeds.best_le
#check GP.Forced.small
#check GP.DualTest.test
#check GP.Upper.general
#check GP.Face.wt_known
#check GP.Face.compare
#check GP.Block.approximation
#check GP.Block.rate
#check GP.Mixture.approx
#check GP.Mixture.tv
#check GP.Realize.build
#check GP.Block.achieve
#check GP.Sharp.one_percent
#check GP.Sharp.full_window
#check GP.Sharp.threshold
#check GP.Sharp.arbitrary_coins
#check GP.Sharp.limit_zero
#check GP.Plateau.near
#check GP.Plateau.moments
#check GP.Plateau.pair_count
#check GP.Plateau.build
#check GP.Plateau.bounds
#check GP.Plateau.achieve
#check GP.Sharp.plateau
#check GP.Sharp.limit_quarter
#print axioms GP.Sharp.threshold
#print axioms GP.Sharp.one_percent
#print axioms GP.Sharp.arbitrary_coins
#print axioms GP.Sharp.limit_zero
#print axioms GP.Sharp.limit_quarter

/-! A fixed query list per seed and the two endpoints of the plateau. -/
#check GP.Certificate.uniform_margin
#print GP.Sharp.Fixed
#print GP.Sharp.possible
#print GP.Sharp.fixedOpt
#check GP.Sharp.fixed_le
#check GP.Sharp.fixed_window
#check GP.Sharp.fixed_threshold
#check GP.Sharp.plateau_nonempty
#check GP.Sharp.plateau_left
#check GP.Sharp.plateau_right
#print axioms GP.Sharp.fixed_threshold
#print axioms GP.Sharp.plateau_right
