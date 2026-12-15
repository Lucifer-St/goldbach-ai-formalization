import FqtTrace

/-! The sum identity is expressed over the integers, with denominators
cleared: if S = 6 R − (q−1)^2, averaging S(v)S(v+h) over v gives the
right-hand bracket. The next module supplies the input by counting
actual irreducible pairs using the existing characteristic-three proof. -/
namespace FqtCov
open Finset
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 3]

def centered (R : F → ℕ) (v : F) : ℤ :=
  6 * (R v : ℤ) - ((Fintype.card F : ℤ) - 1)^2

def identity12 (R : F → ℕ) : Prop := ∀ v : F,
  12 * (R v : ℤ) = 2 * ((Fintype.card F : ℤ)-1)^2 +
    (∑ u ∈ (univ : Finset F).erase 0, ternary (u+v/u)) +
    (Fintype.card F : ℤ) * (∑ y ∈ (univ : Finset F).filter (fun y => y^2 = v), ternary y)

theorem centered_eq_D {R : F → ℕ} (hR : identity12 R) (v : F) :
    (centered R v : ℂ) = D (char3 F) v := by
  have eq := congrArg (fun n : ℤ => (n:ℂ)) (hR v)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow,
    Int.cast_ofNat, Int.cast_one, Int.cast_natCast, sum_K, sum_H] at eq
  unfold centered D
  push_cast
  linear_combination eq / 2

theorem mean_int {R : F → ℕ} (hR : identity12 R) :
    (∑ v : F, centered R v) = 0 := by
  apply Int.cast_injective (α:=ℂ)
  simp only [Int.cast_sum, centered_eq_D hR, mean_zero _ char3_ne_one, Int.cast_zero]

theorem cov_int {R : F → ℕ} (hR : identity12 R) (h : F) :
    (∑ v : F, centered R v * centered R (v+h)) =
    let q := (Fintype.card F : ℤ)
    q * ((q+1) * ((if h = 0 then q else 0) - 1) +
      q * (quadraticChar F h + quadraticChar F (-h))) := by
  apply Int.cast_injective (α:=ℂ)
  simp only [Int.cast_sum, Int.cast_mul, centered_eq_D hR, autocorrelation _ char3_ne_one,
    Int.cast_add, Int.cast_one, Int.cast_sub, Int.cast_natCast, apply_ite, Int.cast_zero]

theorem variance_int {R : F → ℕ} (hR : identity12 R) :
    (∑ v : F, (centered R v)^2) =
      (Fintype.card F : ℤ) * ((Fintype.card F : ℤ)^2 - 1) := by
  have eq := cov_int hR 0
  simp only [add_zero, ite_true, neg_zero, quadraticChar_zero, mul_zero, add_zero] at eq
  simp_rw [sq (centered R _)]
  rw [eq]
  ring

#print axioms centered_eq_D
#print axioms mean_int
#print axioms cov_int
#print axioms variance_int
end
end FqtCov
