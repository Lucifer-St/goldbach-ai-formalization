import FullSpaceBudget

namespace LiLiuRank.FullSpaceBudget
open Finset
open scoped InnerProductSpace BigOperators

/-- Paid by the elementary count of higher powers in either summand, with
m <= log N and L=log N. A common conservative cutoff is L >= 64. -/
theorem power_loss {L : ℝ} (large : 64≤L) :
    16*L^4/(Real.log 2*Real.exp (L/2)) ≤ 1/100 := by
  have u : 0≤(L-64)/64 := by linarith
  have h : L/64 ≤ Real.exp ((L-64)/64) := by linarith [Real.add_one_le_exp ((L-64)/64)]
  have grow := pow_le_pow_left₀ (show 0≤L/64 by linarith) h 4
  rw [←Real.exp_nat_mul] at grow
  have monotone : Real.exp (↑(4:Nat)*((L-64)/64)) ≤ Real.exp ((L-64)/2) := Real.exp_le_exp.mpr (by norm_num; linarith)
  have e1 : 2.7 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have big := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.7) e1 32
  rw [←Real.exp_nat_mul] at big
  norm_num at big
  have lg : 0.69≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  apply (div_le_iff₀ (mul_pos (by linarith) (Real.exp_pos _))).2
  have eq : Real.exp (L/2) = Real.exp 32*Real.exp ((L-64)/2) := by rw [←Real.exp_add]; congr 1; ring
  have lb : 1000000000000*Real.exp ((L-64)/2) ≤ Real.exp (L/2) := by
    rw [eq]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have z := mul_le_mul_of_nonneg_right lg (Real.exp_pos (L/2)).le
  nlinarith only [z,lb,grow.trans monotone,(Real.exp_pos ((L-64)/2)).le]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Rayleigh argument for any m symmetric Dirichlet sine modes with m²<=k.
The two trial estimates are the localized Li–Liu identity and Hardy norm bound. -/
theorem square_root_rank {k m : Nat} {c R sigma A P : ℝ}
    (hc : 0<c) (hc' : c≤1.177) (hR : 22≤R) (hs : 1≤sigma)
    (kk : 1≤k) (mm : m^2≤k) (hA : A≤0.000097)
    (cm : P≤A*sigma/(32*(k:ℝ))) {pwr : ℝ}
    (high : 8*(m:ℝ)*pwr≤1/100)
    (T : H →L[ℂ] H) (sym : IsSelfAdjoint T) (e : HilbertBasis Nat ℂ H)
    (mu : Nat → ℝ) (diag : ∀ j, T (e j)=(mu j:ℂ) • e j) (J : (Fin m → ℂ) →ₗ[ℂ] H)
    (cost : ∀ a, ‖J a‖^2 ≤ (c*(3/4+17*Real.pi^2*(m:ℝ)^2))*(∑ i, ‖a i‖^2))
    (identity : ∀ a, (sigma-8*(m:ℝ)*(P+pwr))*(∑ i, ‖a i‖^2) ≤ (inner ℂ (J a) (T (J a))).re) :
    LiLiuRank.rankAtLeast mu m (sigma/(4*Real.sqrt (c*(1+256*(k:ℝ)^2*R)))) := by
  have kr : (1:ℝ)≤k := by exact_mod_cast kk
  have mr : (m:ℝ)^2 ≤ (k:ℝ) := by exact_mod_cast mm
  have mk : (m:ℝ)≤k := by exact_mod_cast (Nat.le_trans (Nat.le_self_pow (by decide : 2≠0) _) mm)
  have pp : 8*(m:ℝ)*P ≤ 0.000097*sigma/4 := by
    by_cases neg : P<0
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg.le).trans (by positivity)
    · have cm' := (le_div_iff₀ (by linarith : 0<32*(k:ℝ))).mp cm
      nlinarith [mul_le_mul_of_nonneg_right hA (by linarith : 0≤sigma),mul_le_mul_of_nonneg_right mk (le_of_not_gt neg)]
  let t := sigma/(4*Real.sqrt (c*(1+256*(k:ℝ)^2*R)))
  have t0 : 0≤t := by dsimp [t]; positivity
  have coeff := sine_price (by linarith : 0≤sigma) hc hc' hR kr mr
  apply LiLiuRank.rank_of_positive_trial T sym e diag J
  intro a ne
  have coord : ∃ i, a i≠0 := by
    by_contra! z; exact ne (funext z)
  obtain ⟨i,nonzero⟩:=coord
  have pos : 0 < ∑ i, ‖a i‖^2 := Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr nonzero)⟩
  have c0 := mul_le_mul_of_nonneg_left (cost a) t0
  have cl := mul_le_mul_of_nonneg_right coeff pos.le
  have gap : 5*sigma/8 < sigma-8*(m:ℝ)*(P+pwr) := by nlinarith
  change t*‖J a‖^2 < _
  calc _ ≤ (5*sigma/8)*(∑ i, ‖a i‖^2) := c0.trans (by dsimp [t] at *; simpa [mul_assoc] using cl)
       _ < _ := (mul_lt_mul_of_pos_right gap pos).trans_le (identity a)

end LiLiuRank.FullSpaceBudget
