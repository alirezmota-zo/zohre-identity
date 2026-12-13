import Zohre.Fibres
import Zohre.Consequences
import Zohre.Combine
import Zohre.Tails

#print RiemannHypothesis
#print Zohre.Zero
#print Zohre.Upper
#print Zohre.rho
#print Zohre.ZeroList
#print Zohre.XiProducts
#print Zohre.X
#print Zohre.primeFactor
#print Zohre.height
#print Zohre.zohreProduct
#print Zohre.pf
#print Zohre.hf
#print Zohre.Families.Progression
#print Zohre.Families.Relation
#print Zohre.Families.First
#print Zohre.Families.Second
#print Zohre.Families.pw
#print Zohre.Families.po
#print Zohre.Families.wo
#print Zohre.Laurent.K
#print Zohre.Laurent.x
#print Zohre.primeTerm
#print Zohre.zeroTerm
#print Zohre.pr
#print Zohre.wr
#print Zohre.pval
#print Zohre.wval
#print Zohre.truncated

/- 1. Zeros and analytic multiplicity -/
#check Zohre.zeta_multiplicity
#print axioms Zohre.zeta_multiplicity
#check Zohre.upper_multiplicity
#print axioms Zohre.upper_multiplicity
#check Zohre.mult_reflect
#print axioms Zohre.mult_reflect
#check Zohre.zeros
#print axioms Zohre.zeros
#check Zohre.join_bijective
#print axioms Zohre.join_bijective

/- 2. Paired Hadamard product -/
#check Zohre.coeff_sum
#print axioms Zohre.coeff_sum
#check Zohre.hadamard
#print axioms Zohre.hadamard

/- 3. Exact evaluations and equality criterion -/
#check Zohre.X_two
#print axioms Zohre.X_two
#check Zohre.X_three
#print axioms Zohre.X_three
#check Zohre.X_four
#print axioms Zohre.X_four
#check Zohre.analytic_products
#print axioms Zohre.analytic_products
#check Zohre.primeProduct
#print axioms Zohre.primeProduct
#check Zohre.companion
#print axioms Zohre.companion
#check Zohre.criterion_unconditional
#print axioms Zohre.criterion_unconditional

/- 4. Absolute convergence and positivity -/
#check Zohre.absolute_convergence
#print axioms Zohre.absolute_convergence
#check Zohre.positive
#print axioms Zohre.positive
#check Zohre.primes_absolute
#print axioms Zohre.primes_absolute
#check Zohre.zeros_absolute
#print axioms Zohre.zeros_absolute
#check Zohre.companion_absolute
#print axioms Zohre.companion_absolute

/- 5. Input to the RH application in the separate certificate -/
#check Zohre.conclude
#print axioms Zohre.conclude

/- 6. Cancellation for all admissible progressions -/
#check Zohre.prime_eval
#print axioms Zohre.prime_eval
#check Zohre.zero_eval
#print axioms Zohre.zero_eval
#check Zohre.pr_eq
#print axioms Zohre.pr_eq
#check Zohre.wr_eq
#print axioms Zohre.wr_eq
#check Zohre.Families.weight_neg
#print axioms Zohre.Families.weight_neg
#check Zohre.Families.classify
#print axioms Zohre.Families.classify
#check Zohre.Families.positive_relation
#print axioms Zohre.Families.positive_relation
#check Zohre.Families.independent
#print axioms Zohre.Families.independent
#check Zohre.Families.first_progression
#print axioms Zohre.Families.first_progression
#check Zohre.Families.second_progression
#print axioms Zohre.Families.second_progression
#check Zohre.Families.second_endpoints
#print axioms Zohre.Families.second_endpoints
#check Zohre.weights_iff
#print axioms Zohre.weights_iff
#check Zohre.rational_family
#print axioms Zohre.rational_family

/- 7. The explicitly conditional corollary -/
#check Zohre.Laurent.lift_independence
#print axioms Zohre.Laurent.lift_independence
#check Zohre.transcendence
#print axioms Zohre.transcendence
#check Zohre.pair_independence
#print axioms Zohre.pair_independence
#check Zohre.individual_factors
#print axioms Zohre.individual_factors

/- 8. Finite truncation -/
#check Zohre.log_moment
#print axioms Zohre.log_moment
#check Zohre.truncation
#print axioms Zohre.truncation
#check Zohre.finite_bound_of_identity
#print axioms Zohre.finite_bound_of_identity
