import RankCriterion


namespace LiLiuRank.SignedTail
open Finset Complex
open scoped InnerProductSpace BigOperators

def clip (t x : ℝ) : ℝ := min (max x 0) t
def signed (t x : ℝ) : ℝ := max (x-t) 0 - max (-x) 0

theorem identity {t : ℝ} (ht : 0≤t) (x : ℝ) : signed t x=x-clip t x := by
  unfold signed clip
  rcases le_total x 0 with h|h
  · rw [max_eq_right (by linarith : x-t≤0),max_eq_left (by linarith : 0≤-x),
      max_eq_right h,min_eq_left ht]; ring
  · rw [max_eq_left h,max_eq_right (by linarith : -x≤0)]
    rcases le_total x t with hx|hx
    · rw [min_eq_left hx,max_eq_right (by linarith : x-t≤0)]; ring
    · rw [min_eq_right hx,max_eq_left (by linarith : 0≤x-t)]; ring

private theorem clip_bounds {t : ℝ} (ht : 0≤t) (x : ℝ) : 0≤clip t x ∧ clip t x≤t :=
  ⟨le_min (le_max_right ..) ht,min_le_right ..⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Uses the literal scalar function in the frozen signed-tail question. The signed
series converges and its full clipping cost on a vector is between zero and t||v||². -/
theorem interval {t : ℝ} (ht : 0≤t) (T : H →L[ℂ] H) (sym : IsSelfAdjoint T)
    (e : HilbertBasis Nat ℂ H) (mu : Nat → ℝ) (diag : ∀ j, T (e j)=(mu j : ℂ) • e j)
    (v : H) : ∃ z : ℝ, HasSum (fun j => signed t (mu j)*‖inner ℂ (e j) v‖^2) z ∧
      (inner ℂ v (T v)).re - t*‖v‖^2 ≤ z ∧ z ≤ (inner ℂ v (T v)).re := by
  let b := fun j => clip t (mu j)*‖inner ℂ (e j) v‖^2
  have h0 (j) : 0≤b j := mul_nonneg (clip_bounds ht _).1 (sq_nonneg _)
  have hi (j) : b j ≤ t*‖inner ℂ (e j) v‖^2 :=
    mul_le_mul_of_nonneg_right (clip_bounds ht _).2 (sq_nonneg _)
  have cap := (LiLiuRank.parseval e v).mul_left t
  have sm : Summable b := .of_nonneg_of_le h0 hi cap.summable
  let cost := ∑' j, b j
  have lower : 0≤cost := tsum_nonneg h0
  have upper : cost≤t*‖v‖^2 := (sm.tsum_le_tsum hi cap.summable).trans_eq cap.tsum_eq
  have raw := (LiLiuRank.spectral_sum T sym e mu diag v).sub sm.hasSum
  refine ⟨(inner ℂ v (T v)).re-cost,?_,by linarith,by linarith⟩
  apply raw.congr_fun
  intro j
  rw [identity ht,sub_mul]

/-- The upper side uses only a linear arithmetic lower bound on one bump. -/
theorem enough_one_bin {t sigma mass : ℝ} (ht : 0≤t) (T : H →L[ℂ] H) (sym : IsSelfAdjoint T)
    (e : HilbertBasis Nat ℂ H) (mu : Nat → ℝ) (diag : ∀ j, T (e j)=(mu j : ℂ) • e j)
    (v : H) (arithmetic : (inner ℂ v (T v)).re=sigma-mass) (enough : 7*sigma/8≤mass) :
    ∃ z : ℝ, HasSum (fun j => signed t (mu j)*‖inner ℂ (e j) v‖^2) z ∧ z≤sigma/8 := by
  obtain ⟨z,sum,_,up⟩ := interval ht T sym e mu diag v
  exact ⟨z,sum,by linarith⟩

/-- For disjoint mirrored bumps the linear form and the norm are both diagonal.
Any successful combination therefore requires at least one heavy bin. -/
theorem necessary_bin {n : Nat} (a G Q : Fin n → ℝ) (sigma t z : ℝ)
    (unit : ∑ i, a i^2=1) (spectral : sigma-(∑ i, a i^2*G i)-t*(∑ i, a i^2*Q i)≤z)
    (small : z≤sigma/8) : ∃ i, 7*sigma/8 ≤ G i + t*Q i := by
  by_contra! bad
  have hit : ∃ i, a i≠0 := by
    by_contra! none
    simp [none] at unit
  obtain ⟨j,hj⟩ := hit
  have lt : (∑ i, a i^2*(G i+t*Q i)) < ∑ i, a i^2*(7*sigma/8) := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (bad i).le (sq_nonneg _)
    · exact ⟨j,mem_univ _,mul_lt_mul_of_pos_left (bad j) (sq_pos_of_ne_zero hj)⟩
  have split : (∑ i, a i^2*(G i+t*Q i)) = (∑ i, a i^2*G i)+t*(∑ i, a i^2*Q i) := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [split,←Finset.sum_mul,unit,one_mul] at lt
  linarith

theorem price_fraction {c D sigma Q : ℝ} (hc : 0<c) (hD : 0≤D) (hs : 0≤sigma)
    (hQ : Q≤c*(3/4+17*D/64)) :
    sigma/(4*(c*(1+D))) * Q ≤ (17/256+31/(256*(1+D)))*sigma := by
  have dp : 0<1+D := by linarith
  have h := mul_le_mul_of_nonneg_left hQ (div_nonneg hs (by positivity : 0≤4*(c*(1+D))))
  apply h.trans_eq
  field_simp
  ring

theorem peak {u : ℝ} (lo : 0<u) (hi : u<1) :
    Real.exp (-(1/(u*(1-u)))) ≤ Real.exp (-4) := by
  apply Real.exp_le_exp.mpr
  have p : 0<u*(1-u) := mul_pos lo (by linarith)
  have h : 4≤1/(u*(1-u)) := (le_div_iff₀ p).mpr (by nlinarith [sq_nonneg (u-1/2)])
  linarith

end LiLiuRank.SignedTail
