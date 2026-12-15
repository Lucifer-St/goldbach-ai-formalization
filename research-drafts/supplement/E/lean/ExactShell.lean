import R6WalshVerified

/-! Paper E, §§2, 7 and 8. A word is its set of nonzero positions.
For any real weights, the exact shell correlation is the sum of the
squared normalized Walsh coefficients against the without-replacement
kernel. The identities below include the two endpoints. -/

open Finset
open scoped BigOperators symmDiff
namespace PrimeShell
noncomputable section

abbrev Bits (k : ℕ) := Finset (Fin k)
variable {k : ℕ}

def cube (k : ℕ) := (univ : Bits k).powerset
def layer (k j : ℕ) := (univ : Bits k).powersetCard j
def sign (x : Bits k) (i : Fin k) : ℝ := if i ∈ x then -1 else 1
def χ (s x : Bits k) : ℝ := ∏ i ∈ s, sign x i

@[simp] lemma mem_cube (x : Bits k) : x ∈ cube k := by simp [cube]
@[simp] lemma mem_layer (x : Bits k) (j : ℕ) : x ∈ layer k j ↔ x.card = j := by
  simp [layer]
@[simp] lemma layer_card (k j : ℕ) : (layer k j).card = k.choose j := by
  simp [layer, card_powersetCard]

lemma χ_formula (s x : Bits k) : χ s x = (-1:ℝ)^(s ∩ x).card := by
  simp [χ, sign]

lemma χ_swap (s x : Bits k) : χ s x = χ x s := by
  rw [χ_formula, χ_formula x, inter_comm]

@[simp] lemma χ_abs (s x : Bits k) : |χ s x| = 1 := by simp [χ_formula]
@[simp] lemma χ_sq (s x : Bits k) : χ s x ^ 2 = 1 := by
  rw [← sq_abs, χ_abs, one_pow]

lemma χ_flip (s x a : Bits k) : χ s (x ∆ a) = χ s x * χ s a := by
  unfold χ
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hx : i ∈ x <;> by_cases ha : i ∈ a <;> simp [sign, mem_symmDiff, hx, ha]

lemma orthogonal (x y : Bits k) :
    ∑ s ∈ cube k, χ s x * χ s y = if x = y then (2:ℝ)^k else 0 := by
  simp_rw [← χ_flip, χ, cube]
  rw [← prod_add_one]
  split_ifs with h
  · subst y
    simp [sign, one_add_one_eq_two]
  · obtain ⟨i, hi⟩ := Finset.symmDiff_nonempty.mpr h
    exact prod_eq_zero (mem_univ i) (by simp [sign, hi])

def raw (g : Bits k → ℝ) (s : Bits k) := ∑ x ∈ cube k, g x * χ s x
def fourier (g : Bits k → ℝ) (s : Bits k) := raw g s / (2:ℝ)^k

theorem inversion (g : Bits k → ℝ) (y : Bits k) :
    ∑ s ∈ cube k, raw g s * χ s y = g y * (2:ℝ)^k := by
  simp_rw [raw, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, orthogonal]
  simp

/-- The exact transform identity for each individual XOR mask, before normalization. -/
theorem xor_correlation (g : Bits k → ℝ) (a : Bits k) :
    ∑ s ∈ cube k, raw g s ^ 2 * χ s a =
      (∑ x ∈ cube k, g x * g (x ∆ a)) * (2:ℝ)^k := by
  calc
    _ = ∑ s ∈ cube k, ∑ x ∈ cube k, g x * (raw g s * χ s (x ∆ a)) := by
      refine sum_congr rfl fun s _ => ?_
      simp_rw [χ_flip, ← mul_assoc, mul_right_comm (g _) (raw g s), ← sum_mul]
      rw [← raw]; ring
    _ = _ := by
      rw [sum_comm]
      simp_rw [← mul_sum, inversion, ← mul_assoc, ← sum_mul]

def P (s : Bits k) (j : ℕ) : ℝ := (∑ a ∈ layer k j, χ a s) / (k.choose j : ℝ)
def shell (g : Bits k → ℝ) (j : ℕ) : ℝ :=
  (∑ a ∈ layer k j, ∑ x ∈ cube k, g x * g (x ∆ a)) / ((2:ℝ)^k * k.choose j)

theorem shell_spectrum (g : Bits k → ℝ) (j : ℕ) :
    shell g j = ∑ s ∈ cube k, fourier g s ^ 2 * P s j := by
  unfold shell fourier P
  simp_rw [div_pow, div_mul_div_comm, mul_sum, ← sum_div]
  rw [sum_comm (s := cube k)]
  have h (a : Bits k) : ∑ s ∈ cube k, raw g s ^ 2 * χ a s =
      (∑ x ∈ cube k, g x * g (x ∆ a)) * (2:ℝ)^k := by
    simp_rw [χ_swap a]
    exact xor_correlation g a
  simp_rw [h, ← sum_mul]
  rw [pow_two, mul_assoc, mul_comm (∑ a ∈ layer k j, ∑ x ∈ cube k, g x * g (x ∆ a)) ((2:ℝ)^k),
    mul_div_mul_left _ _ (show (2:ℝ)^k ≠ 0 by positivity)]

lemma P_zero (s : Bits k) : P s 0 = 1 := by simp [P, layer, powersetCard_zero, χ]

lemma P_bound (s : Bits k) (j : ℕ) : |P s j| ≤ 1 := by
  by_cases hj : j ≤ k
  · have hp : 0 < (k.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
    rw [P, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    exact (abs_sum_le_sum_abs _ _).trans (by simp)
  · simp [P, Nat.choose_eq_zero_of_lt (not_le.mp hj)]

lemma χ_compl (a s : Bits k) : χ aᶜ s = (-1:ℝ)^s.card * χ a s := by
  have h : χ a s * χ aᶜ s = χ univ s := a.prod_mul_prod_compl (sign s)
  have u : χ univ s = (-1:ℝ)^s.card := by simp [χ_formula]
  rw [← u, ← h, mul_right_comm, ← pow_two, χ_sq, one_mul]

lemma P_reflect (s : Bits k) {j : ℕ} (hj : j ≤ k) :
    P s (k-j) = (-1:ℝ)^s.card * P s j := by
  have h : (∑ a ∈ layer k j, χ aᶜ s) = ∑ b ∈ layer k (k-j), χ b s := by
    refine sum_bij' (fun a _ => aᶜ) (fun b _ => bᶜ) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp [card_compl, (mem_layer a j).mp ha]
    · intro b hb
      simp [card_compl, (mem_layer b _).mp hb, Nat.sub_sub_self hj]
    · intros; simp
    · intros; simp
    · intros; rfl
  rw [P, ← h, Nat.choose_symm hj]
  simp_rw [χ_compl, ← mul_sum, P, mul_div_assoc]



/-- The two orientations of a cover in the Boolean lattice, with arbitrary weights. -/
lemma adjacent (k j : ℕ) (F : Bits k → Bits k → Fin k → ℝ) :
    ∑ a ∈ layer k (j+1), ∑ i ∈ a, F a (a.erase i) i =
    ∑ b ∈ layer k j, ∑ i ∈ bᶜ, F (insert i b) b i := by
  rw [sum_sigma' (σ := fun _ => Fin k), sum_sigma' (σ := fun _ => Fin k)]
  refine sum_bij'
    (fun p _ => ⟨p.1.erase p.2, p.2⟩)
    (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, i⟩ h
    simp only [mem_sigma, mem_layer] at h
    simp [card_erase_of_mem h.2, h.1]
  · rintro ⟨b, i⟩ h
    simp only [mem_sigma, mem_layer, mem_compl] at h
    simp [card_insert_of_notMem h.2, h.1]
  · rintro ⟨a, i⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]
  · rintro ⟨b, i⟩ h
    simp only [mem_sigma, mem_compl] at h
    simp [erase_insert h.2]
  · rintro ⟨a, i⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]

def K (s : Bits k) (j : ℕ) := ∑ a ∈ layer k j, χ a s

lemma up (s : Bits k) (j : ℕ) :
    (∑ a ∈ layer k j, ∑ i ∈ aᶜ, χ a s * sign s i) = (j+1:ℝ) * K s (j+1) := by
  calc
    _ = ∑ a ∈ layer k j, ∑ i ∈ aᶜ, χ (insert i a) s := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun i hi => ?_
      rw [χ, χ, prod_insert (mem_compl.mp hi), mul_comm]
    _ = ∑ a ∈ layer k (j+1), ∑ _i ∈ a, χ a s :=
      (adjacent k j (fun a _ _ => χ a s)).symm
    _ = _ := by
      rw [K, mul_sum]
      refine sum_congr rfl fun a ha => ?_
      simp [(mem_layer a _).mp ha]

lemma down (s : Bits k) {j : ℕ} (hj : j ≤ k) :
    (∑ a ∈ layer k (j+1), ∑ i ∈ a, χ a s * sign s i) = ((k:ℝ)-j) * K s j := by
  calc
    _ = ∑ a ∈ layer k (j+1), ∑ i ∈ a, χ (a.erase i) s := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun i hi => ?_
      have he : χ a s = sign s i * χ (a.erase i) s := by
        exact (mul_prod_erase a (sign s) hi).symm
      have hs : sign s i * sign s i = 1 := by unfold sign; split <;> norm_num
      rw [he, mul_right_comm, hs, one_mul]
    _ = ∑ b ∈ layer k j, ∑ _i ∈ bᶜ, χ b s :=
      adjacent k j (fun _ b _ => χ b s)
    _ = _ := by
      rw [K, mul_sum]
      refine sum_congr rfl fun a ha => ?_
      simp [card_compl, (mem_layer a _).mp ha, Nat.cast_sub hj]

lemma sign_sum (s : Bits k) : (∑ i, sign s i) = (k:ℝ) - 2*s.card := by
  have h (i : Fin k) : sign s i = 1 - if i ∈ s then (2:ℝ) else 0 := by
    unfold sign; split <;> norm_num
  simp [h, sum_sub_distrib, mul_comm]

lemma raw_rec (s : Bits k) {j : ℕ} (hj : j ≤ k) :
    ((k:ℝ)-2*s.card) * K s (j+1) =
      ((k:ℝ)-j) * K s j + ((j:ℝ)+1+1) * K s (j+2) := by
  have hu := up s (j+1)
  push_cast at hu
  rw [← down s hj, ← hu, ← sum_add_distrib]
  rw [← sign_sum, mul_comm, K, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_add_sum_compl, mul_sum]

lemma K_eq (s : Bits k) {j : ℕ} (hj : j ≤ k) : K s j = (k.choose j : ℝ) * P s j := by
  have hp : 0 < (k.choose j:ℝ) := by exact_mod_cast Nat.choose_pos hj
  rw [P, mul_div_cancel₀ _ hp.ne', K]

lemma P_one (s : Bits k) (hk : 0 < k) : P s 1 = 1 - 2*(s.card:ℝ)/k := by
  have h := up s 0
  simp [layer, powersetCard_zero, χ, sign_sum] at h
  have hk' : (k:ℝ) ≠ 0 := by positivity
  change K s 1 / (k.choose 1:ℝ) = _
  rw [← h, Nat.choose_one_right, sub_div, div_self hk']

lemma choose_step {j : ℕ} (hj : j ≤ k) :
    (k.choose (j+1):ℝ)*((j:ℝ)+1) = (k.choose j:ℝ)*((k:ℝ)-j) := by
  simpa [Nat.cast_sub hj] using congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq k j)

/-- Equation (kraw), with l = j + 1 and k λ = k - 2m. -/
theorem krawtchouk (s : Bits k) {j : ℕ} (hj : j+2 ≤ k) :
    ((k:ℝ)-(j+1)) * P s (j+2) =
      ((k:ℝ)-2*s.card) * P s (j+1) - ((j:ℝ)+1) * P s j := by
  have h0 : j ≤ k := by omega
  have h1 : j+1 ≤ k := by omega
  have hr := raw_rec s h0
  rw [K_eq s h1, K_eq s h0, K_eq s hj] at hr
  have hp : 0 < (k.choose (j+1):ℝ) := by exact_mod_cast Nat.choose_pos h1
  have h2 := choose_step h1
  push_cast at h2
  apply mul_left_cancel₀ hp.ne'
  linear_combination -hr + P s j * choose_step h0 - P s (j+2) * h2

theorem P_radial {s t : Bits k} (hst : s.card = t.card) {j : ℕ}
    (hj : j ≤ k) : P s j = P t j := by
  induction j using Nat.twoStepInduction with
  | zero => rw [P_zero, P_zero]
  | one => rw [P_one _ hj, P_one _ hj, hst]
  | more j h0 h1 =>
    have hlt : (j:ℝ)+1 < k := by exact_mod_cast (show j+1 < k by omega)
    apply mul_left_cancel₀ (sub_ne_zero.mpr hlt.ne')
    rw [krawtchouk s hj, krawtchouk t hj, hst, h0 (by omega), h1 (by omega)]

def W (g : Bits k → ℝ) (m : ℕ) := ∑ s ∈ layer k m, fourier g s ^ 2

lemma exists_level (k m : ℕ) (hm : m ≤ k) : ∃ s : Bits k, s.card = m := by
  have h : m ≤ (univ : Bits k).card := by simpa using hm
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq h
  exact ⟨s, hs⟩

def representative (k m : ℕ) : Bits k :=
  if hm : m ≤ k then Classical.choose (exists_level k m hm) else ∅

lemma rep_card {m : ℕ} (hm : m ≤ k) : (representative k m).card = m := by
  rw [representative, dite_eq_left hm]
  exact Classical.choose_spec (exists_level k m hm)

/-- In the manuscript's notation, p k j m is P_j(m). -/
def p (k j m : ℕ) := P (representative k m) j

/-- The level-by-level formula u_{k,j} = ∑ W_m P_j(m) used in §7. -/
theorem shell_by_level (g : Bits k → ℝ) {j : ℕ} (hj : j ≤ k) :
    shell g j = ∑ m ∈ range (k+1), W g m * p k j m := by
  rw [shell_spectrum, cube, sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun m hm => ?_
  rw [W, sum_mul]
  refine sum_congr rfl fun s hs => ?_
  have he : s.card = m := (mem_powersetCard.mp hs).2
  have hm' : m ≤ k := Nat.le_of_lt_succ (mem_range.mp hm)
  exact congrArg (fourier g s ^ 2 * ·) (P_radial (he.trans (rep_card hm').symm) hj)

theorem parseval (g : Bits k → ℝ) :
    (∑ m ∈ range (k+1), W g m) = (∑ x ∈ cube k, g x ^ 2) / (2:ℝ)^k := by
  have h := shell_by_level g (Nat.zero_le k)
  have hz (x : Bits k) : x ∆ ∅ = x := by ext; simp [mem_symmDiff]
  simpa [p, P_zero, shell, layer, powersetCard_zero, hz, pow_two] using h.symm

/-- A deterministic version of the short-shell estimate in §7.
The hypothesis is exactly t k ≤ |s| ≤ (1-t) k in centered form. -/
lemma contracting (s : Bits k) {j : ℕ} (hj : j+2 ≤ k)
    {t r : ℝ} (ht : 0 ≤ t)
    (hs : |(k:ℝ)-2*s.card| ≤ (1-2*t)*k)
    (hsmall : (4:ℝ)*(j+1) ≤ t*k)
    (hr : 0 ≤ r) (h0 : |P s j| ≤ r) (h1 : |P s (j+1)| ≤ r) :
    |P s (j+2)| ≤ (1-t)*r := by
  have hj' : (j:ℝ)+1 < k := by exact_mod_cast (show j+1 < k by omega)
  have hp := sub_pos.mpr hj'
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul, krawtchouk s hj, abs_of_pos hp]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < j+1 by positivity)]
  calc
    _ ≤ ((1-2*t)*k)*r + ((j:ℝ)+1)*r := by
      exact add_le_add (mul_le_mul hs h1 (abs_nonneg _) ((abs_nonneg _).trans hs))
        (mul_le_mul_of_nonneg_left h0 (by positivity))
    _ ≤ _ := by
      rw [← add_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hr
      nlinarith [mul_nonneg ht (show (0:ℝ) ≤ j+1 by positivity)]

theorem short_decay (s : Bits k) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hs : |(k:ℝ)-2*s.card| ≤ (1-2*t)*k)
    {j : ℕ} (hj : j ≤ k) (hsmall : (4:ℝ)*j ≤ t*k + 4) :
    |P s j| ≤ (1-t/2)^j := by
  have hq : 0 ≤ 1-t/2 := by linarith
  induction j using Nat.twoStepInduction with
  | zero => simp [P_zero]
  | one =>
    have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hdiv : 1-2*(s.card:ℝ)/k = ((k:ℝ) - 2*s.card)/k := by field_simp
    rw [P_one s hj, hdiv, abs_div, abs_of_pos hk, pow_one,
      div_le_iff₀ hk]
    exact hs.trans (mul_le_mul_of_nonneg_right (by linarith) hk.le)
  | more j ih0 ih1 =>
    push_cast at hsmall
    have h0 := ih0 (by omega) (by linarith)
    have h1 := ih1 (by omega) (by push_cast; linarith)
    rw [pow_succ] at h1
    have h1' := h1.trans (mul_le_of_le_one_right (pow_nonneg hq j) (by linarith))
    refine (contracting s hj ht hs (by linarith) (pow_nonneg hq j) h0 h1').trans ?_
    rw [pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) (pow_nonneg hq j)


open Filter
open scoped Topology


def digits (k : ℕ) (x : Fin (2^k)) : Bits k :=
  univ.filter (fun i => x.val.testBit i.val)

lemma digits_inj (k : ℕ) : Function.Injective (digits k) := by
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · have e := congrArg (fun s : Bits k => (⟨i,hi⟩ : Fin k) ∈ s) h
    simpa [digits] using e
  · have hle : 2^k ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hle),
        Nat.testBit_lt_two_pow (y.isLt.trans_le hle)]

def words (k : ℕ) : Fin (2^k) ≃ Bits k :=
  Equiv.ofBijective (digits k)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨digits_inj k, by simp [Bits, Fintype.card_finset]⟩)

def weight (k : ℕ) (x : Bits k) := WalshEndpoints.f ((words k).symm x).val

lemma words_sum (k : ℕ) (g : Bits k → ℝ) :
    (∑ s ∈ cube k, g s) = ∑ x : Fin (2^k), g (words k x) := by
  rw [cube, powerset_univ, Equiv.sum_comp]

theorem prime_constant (k : ℕ) : W (weight k) 0 = WalshEndpoints.A k 0 := by
  rw [W, layer, powersetCard_zero, sum_singleton, fourier, raw, words_sum,
    WalshEndpoints.A_zero]
  simp only [weight, Equiv.symm_apply_apply, χ, prod_empty, mul_one]
  rw [Fin.sum_univ_eq_sum_range]

theorem prime_constant_limit :
    Tendsto (fun k => W (weight k) 0) atTop (𝓝 1) := by
  simp_rw [prime_constant]
  exact WalshEndpoints.tend_A

/-- Hamming distance between the k least significant digits. -/
def distance (k x y : ℕ) :=
  ((univ : Bits k).filter fun i => x.testBit i.val ≠ y.testBit i.val).card

lemma words_distance (x y : Fin (2^k)) :
    (words k x ∆ words k y).card = distance k x.val y.val := by
  change (digits k x ∆ digits k y).card = _
  unfold distance
  congr 1
  ext i
  simp only [mem_symmDiff, digits, mem_filter, mem_univ, true_and]
  cases x.val.testBit i.val <;> cases y.val.testBit i.val <;> decide

lemma mask_sum (g : Bits k → ℝ) (j : ℕ) (x : Bits k) :
    (∑ a ∈ layer k j, g x * g (x ∆ a)) =
      ∑ y ∈ cube k, if (x ∆ y).card = j then g x * g y else 0 := by
  rw [← sum_filter]
  have h (a : Bits k) : x ∆ (x ∆ a) = a := by simp
  refine sum_bij' (fun a _ => x ∆ a) (fun y _ => x ∆ y) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp [h, (mem_layer a j).mp ha]
  · intro y hy
    exact (mem_layer _ _).mpr (mem_filter.mp hy).2
  · intro a _; exact h a
  · intro y _; exact h y
  · intros; rfl

def primePairs (k j : ℕ) :=
  (∑ x : Fin (2^k), ∑ y : Fin (2^k),
    if distance k x.val y.val = j then WalshEndpoints.f x.val * WalshEndpoints.f y.val else 0) /
      ((2:ℝ)^k * k.choose j)

theorem prime_spectrum {k j : ℕ} (hj : j ≤ k) :
    primePairs k j = ∑ m ∈ range (k+1), W (weight k) m * p k j m := by
  rw [← shell_by_level _ hj, shell, sum_comm]
  simp_rw [mask_sum, words_sum, words_distance, weight, Equiv.symm_apply_apply]
  rfl

end
end PrimeShell
#print axioms PrimeShell.prime_constant_limit
#print axioms PrimeShell.prime_spectrum
#print axioms PrimeShell.xor_correlation
#print axioms PrimeShell.P_bound
#print axioms PrimeShell.P_reflect
#print axioms PrimeShell.P_one
#print axioms PrimeShell.krawtchouk
#print axioms PrimeShell.shell_by_level
#print axioms PrimeShell.parseval
#print axioms PrimeShell.short_decay
