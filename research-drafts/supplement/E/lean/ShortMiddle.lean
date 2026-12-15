import ExactShell

/-! Paper E §7. The short-shell estimate with the λ² + j/k saving.
The last theorem sums this pointwise inequality over arbitrary middle
Walsh levels, leaving the two moment sums explicit. -/

open Finset
namespace PrimeShell
noncomputable section
variable {k : ℕ}

def absEigen (k m : ℕ) := |(k:ℝ)-2*m| / k

lemma step_majorant (s : Bits k) {j : ℕ} (hj : j+2 ≤ k)
    {u : ℝ} (hu : (j:ℝ)+1 ≤ u) (hu' : 2*u ≤ k) :
    |P s (j+2)| ≤
      2 * (absEigen k s.card * |P s (j+1)| + u/k * |P s j|) := by
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hj' : (j:ℝ)+1 < k := by exact_mod_cast (show j+1 < k by omega)
  have hp := sub_pos.mpr hj'
  have h : ((k:ℝ)-(j+1)) * |P s (j+2)| ≤
      |(k:ℝ)-2*s.card| * |P s (j+1)| + u * |P s j| := by
    rw [← abs_of_pos hp, ← abs_mul, krawtchouk s hj]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < j+1 by positivity)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
  unfold absEigen
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← mul_div_assoc,
    le_div_iff₀ hk, mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

theorem short_refined (s : Bits k) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hs : |(k:ℝ)-2*s.card| ≤ (1-2*t)*k) {j : ℕ} (hj : j+3 ≤ k)
    (hsmall : (4:ℝ)*(j+2) ≤ t*k) :
    |P s (j+3)| ≤ (4 * absEigen k s.card ^ 2 + 6 * (((j:ℝ)+2)/k)) * (1-t/2)^j := by
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hu : (2:ℝ)*(j+2) ≤ k := by nlinarith [mul_le_mul_of_nonneg_right ht' hk.le]
  have ha : 0 ≤ absEigen k s.card := by unfold absEigen; positivity
  have ha' : absEigen k s.card ≤ 1 := by
    unfold absEigen
    rw [div_le_iff₀ hk]
    exact hs.trans (mul_le_mul_of_nonneg_right (by linarith) hk.le)
  have hq : 0 ≤ 1-t/2 := by linarith
  let r := (1-t/2)^j
  have hr : 0 ≤ r := pow_nonneg hq _
  have q0 : |P s j| ≤ r := short_decay s ht ht' hs (by omega) (by linarith)
  have q1 : |P s (j+1)| ≤ r := by
    refine (short_decay s ht ht' hs (by omega : j+1 ≤ k) (by push_cast; linarith)).trans ?_
    rw [pow_succ]
    exact mul_le_of_le_one_right hr (by linarith)
  let b := ((j:ℝ)+2)/k
  have hb : 0 ≤ b := by unfold b; positivity
  have q2 : |P s (j+2)| ≤ 2*(absEigen k s.card*r+b*r) := by
    apply le_trans (step_majorant s (u := (j:ℝ)+2) (by omega : j+2 ≤ k) (by linarith) hu)
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left q1 ha)
      (mul_le_mul_of_nonneg_left q0 hb)) (by norm_num)
  refine (step_majorant s (u := (j:ℝ)+2) hj (by push_cast; linarith) hu).trans ?_
  calc
    _ ≤ 2*(absEigen k s.card * (2*(absEigen k s.card*r+b*r))+b*r) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left q2 ha)
        (mul_le_mul_of_nonneg_left q1 hb)) (by norm_num)
    _ ≤ (4 * absEigen k s.card ^ 2 + 6 * b) * r := by
      have hs' := mul_le_mul_of_nonneg_right ha' (mul_nonneg hb hr)
      linear_combination 4 * hs'

theorem middle_sum (g : Bits k → ℝ) (mid : Finset ℕ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hmid : ∀ m ∈ mid, m ≤ k ∧ |(k:ℝ)-2*m| ≤ (1-2*t)*k)
    {j : ℕ} (hj : j+3 ≤ k) (hsmall : (4:ℝ)*(j+2) ≤ t*k) :
    |∑ m ∈ mid, W g m * p k (j+3) m| ≤
      (4 * (∑ m ∈ mid, W g m * absEigen k m ^ 2) +
        6 * (((j:ℝ)+2)/k) * ∑ m ∈ mid, W g m) * (1-t/2)^j := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib, sum_mul]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hm', hc⟩ := hmid m hm
  have hW : 0 ≤ W g m := sum_nonneg fun _ _ => sq_nonneg _
  have h := short_refined (representative k m) ht ht' (by rwa [rep_card hm']) hj hsmall
  rw [rep_card hm'] at h
  rw [abs_mul, abs_of_nonneg hW, p]
  exact (mul_le_mul_of_nonneg_left h hW).trans (le_of_eq (by ring))

/-- The estimate after inserting the two analytic moment bounds.
Neither bound is assumed for the whole spectrum outside the selected set. -/
theorem middle_control (g : Bits k → ℝ) (mid : Finset ℕ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hmid : ∀ m ∈ mid, m ≤ k ∧ |(k:ℝ)-2*m| ≤ (1-2*t)*k)
    {j : ℕ} (hj : j+3 ≤ k) (hsmall : (4:ℝ)*(j+2) ≤ t*k)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₂ : (∑ m ∈ mid, W g m * absEigen k m ^ 2) ≤ A)
    (h₀ : (∑ m ∈ mid, W g m) ≤ B*k) :
    |∑ m ∈ mid, W g m * p k (j+3) m| ≤
      (4*A + 6*((j:ℝ)+2)*B) * Real.exp (-t*j/2) := by
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hq : 0 ≤ 1-t/2 := by linarith
  have hq' : 1-t/2 ≤ Real.exp (-(t/2)) := by linarith [Real.add_one_le_exp (-(t/2))]
  have he : (1-t/2)^j ≤ Real.exp (-t*j/2) := by
    rw [show -t*j/2 = (j:ℝ)*(-(t/2)) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hq hq' j
  refine (middle_sum g mid ht ht' hmid hj hsmall).trans ?_
  refine mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left h₂ (by norm_num)) ?_)
    he (pow_nonneg hq j) (by positivity)
  refine (mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 6 * (((j:ℝ)+2)/k) by positivity)).trans ?_
  exact le_of_eq (by field_simp)

end
end PrimeShell

#print axioms PrimeShell.short_refined
#print axioms PrimeShell.middle_sum
#print axioms PrimeShell.middle_control
