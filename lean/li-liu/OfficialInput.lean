import SignedTailOutcome
import Conjectures.Goldbach.LiLiuSquareRootExceptionalSet

namespace SignedDensity
open LiLiuRank.SignedBinFacts Filter
open scoped Topology

/-- The all-conductor input used by the analytic bounds is the public project's
actual Main theorem. It is stronger than the frozen prompt's one-modulus hypothesis. -/
theorem project_grh : GRH := LFunction_eq_zero_re

theorem project_uniform_covariance : ∀ᶠ X : Nat in atTop, ∀ N : Nat,
    X≤2*N → N≤X → Even N → ∀ i : Fin (2*count N),
    |binMass N (count N) i-binCovariance N (cutoff X) (count N) i-sigma N| ≤
      22*sigma N/scale X := uniform_covariance project_grh

theorem project_covariance_pays : ∀ᶠ X : Nat in atTop, ∀ N : Nat,
    X≤2*N → N≤X → Even N → ∀ i : Fin (2*count N),
    -(3*sigma N/32)≤binCovariance N (cutoff X) (count N) i →
      7*sigma N/8≤binMass N (count N) i := covariance_pays project_grh

#print axioms project_grh
#print axioms project_uniform_covariance
#print axioms project_covariance_pays
end SignedDensity
