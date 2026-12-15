import BlueChar3CubicGoldbachSecondaryTerm
import FqtIntegerLaw

/-! # Exact shift-covariance law for the actual irreducible-pair count

Over a finite field F of characteristic 3, fix c and let the parameter v
specify d = c² − (v+c)³. For G = T²+aT+b count the ordered coefficient
choices (a,b) such that G and T³+T²+cT+d−G are both irreducible.
The proof uses the verified degree-2/degree-3 identity and elementary
additive orthogonality. No preprint result is taken as an axiom. -/
namespace FqtCov
open Finset Polynomial
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] [CharP F 3]

def pairs (c v : F) : ℕ := by
  classical
  let d := c^2 - (v+c)^3
  let P := (X : Polynomial F)^3 + X^2 + C c * X + C d
  let g := fun z : F × F => (X : Polynomial F)^2 + C z.1 * X + C z.2
  exact ((univ : Finset (F × F)).filter (fun z =>
    Irreducible (g z) ∧ Irreducible (P - g z))).card

theorem pair_identity (c : F) : identity12 (pairs c) := by
  classical
  intro v
  have h := Conjectures.Goldbach.BlueChar3CubicGoldbachSecondaryTerm
    F c (c^2-(v+c)^3) (v+c) (by ring)
  simpa only [pairs, ternary, add_sub_cancel_right] using h

/-- Mean of the actual count: (q−1)²/6. -/
theorem pair_mean (c : F) :
    (∑ v : F, centered (pairs c) v) = 0 :=
  mean_int (pair_identity c)

/-- Variance of the actual count: (q²−1)/36. -/
theorem pair_variance (c : F) :
    (∑ v : F, (centered (pairs c) v)^2) =
      (Fintype.card F : ℤ) * ((Fintype.card F : ℤ)^2 - 1) :=
  variance_int (pair_identity c)

/-- Integer form of the covariance, with 36q cleared on the left.
The shift is in v, so replacing v by v+h moves d by −h³. -/
theorem pair_covariance (c h : F) :
    (∑ v : F, centered (pairs c) v * centered (pairs c) (v+h)) =
    let q := (Fintype.card F : ℤ)
    q * ((q+1) * ((if h = 0 then q else 0) - 1) +
      q * (quadraticChar F h + quadraticChar F (-h))) :=
  cov_int (pair_identity c) h

#print axioms Conjectures.Goldbach.BlueChar3CubicGoldbachSecondaryTerm
#print axioms pair_identity
#print axioms pair_mean
#print axioms pair_variance
#print axioms pair_covariance
end
end FqtCov
