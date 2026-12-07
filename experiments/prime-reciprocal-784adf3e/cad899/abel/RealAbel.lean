import Mathlib
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Cuts.Refute381823bab84c203ff962aeb2
import cad899.PrimePowerCredit
import cad899.SharpenedTail

namespace MertensGrid.Abel
open Finset Filter Topology Real MeasureTheory Asymptotics Mertens GoldbachMertensSum
open scoped Interval
noncomputable section

def primeSum (x : ℝ) := ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p

def strictSum (x : ℝ) := ∑ p ∈ (range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / p

def mertensConstant := Real.eulerMascheroniConstant +
  ∑' p : Nat.Primes, (log (1 - 1 / ((p : ℕ) : ℝ)) + 1 / ((p : ℕ) : ℝ))

-- Two endpoint identities from Taskc98e29c7, with the frozen normalization.
private theorem constant_eq : mertensConstant = M := by
  let g : ℕ → ℝ := fun p => log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)
  have hid : (∑' p : Nat.Primes, g p.val) = ∑' n : ℕ, M_eq_summand n := by
    change (∑' p : {n : ℕ // n ∈ {k : ℕ | k.Prime}}, g p.val) = _
    rw [tsum_subtype (s := {k : ℕ | k.Prime}) g]
    apply tsum_congr
    intro n
    by_cases h : n.Prime <;> simp [Set.indicator, g, M_eq_summand, h]
  rw [mertensConstant, show (∑' p : Nat.Primes, (log (1 - 1 / ((p : ℕ) : ℝ)) + 1 / ((p : ℕ) : ℝ))) =
    ∑' p : Nat.Primes, g p.val from rfl, hid, tsum_M_eq_summand_eq, γ.eq_eulerMascheroni]
  ring

private theorem strict_endpoint (x : ℝ) (hx : 0 < x) : primeSum x ≤ strictSum x + 1 / x := by
  classical
  let A := (range ⌈x⌉₊).filter Nat.Prime
  let B := (Ioc 0 ⌊x⌋₊).filter Nat.Prime
  have hAB : A ⊆ B := by
    intro p hp
    obtain ⟨h, hh⟩ := mem_filter.mp hp
    have hpx : (p : ℝ) < x := Nat.lt_ceil.mp (mem_range.mp h)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hh.pos, (Nat.le_floor_iff hx.le).mpr hpx.le⟩, hh⟩
  have hr (p : ℕ) (hp : p ∈ B \ A) : (p : ℝ) = x := by
    obtain ⟨hb, ha⟩ := mem_sdiff.mp hp
    obtain ⟨hI, hh⟩ := mem_filter.mp hb
    refine le_antisymm ((Nat.le_floor_iff hx.le).mp (mem_Ioc.mp hI).2) ?_
    by_contra! hl
    exact ha (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hl), hh⟩)
  have hc : (B \ A).card ≤ 1 := by
    rw [card_le_one]
    intro p hp q hq
    exact_mod_cast (hr p hp).trans (hr q hq).symm
  have hsum := sum_sdiff (f := fun p : ℕ => 1 / (p : ℝ)) hAB
  have hmax : (∑ p ∈ B \ A, 1 / (p : ℝ)) ≤ 1 / x := by
    rw [sum_congr rfl (fun (p : ℕ) hp => show 1 / (p : ℝ) = 1 / x by rw [hr p hp]), sum_const, nsmul_eq_mul]
    simpa using mul_le_mul_of_nonneg_right (show ((B \ A).card : ℝ) ≤ 1 by exact_mod_cast hc)
      (by positivity : 0 ≤ 1 / x)
  change (∑ p ∈ B, 1 / (p : ℝ)) ≤ (∑ p ∈ A, 1 / (p : ℝ)) + 1 / x
  linarith only [hsum, hmax]

-- Adapted from Taskbae69ead3. This only uses the public smooth Abel bridge.
private theorem psi_prefix (t : ℝ) :
    Chebyshev.psi t = ∑ n ∈ Icc 0 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n := by
  have hi : Icc 0 ⌊t⌋₊ = insert 0 (Ioc 0 ⌊t⌋₊) := by
    ext n
    simp only [mem_Icc, mem_insert, mem_Ioc]
    omega
  rw [Chebyshev.psi, hi, sum_insert (by simp only [mem_Ioc, lt_self_iff_false, false_and, not_false_eq_true])]
  rw [ArithmeticFunction.map_zero, zero_add]

theorem harmonic_increment {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, harmonicWeight n) - (log (log b) - log (log a)) =
      (Chebyshev.psi b - b) * w b - (Chebyshev.psi a - a) * w a +
      ∫ t in a..b, (Chebyshev.psi t - t) * g t := by
  have hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ w t :=
    fun t ht => (w_hasDerivAt (ha.trans ht.1)).differentiableAt
  have hderiv : IntegrableOn (deriv w) (Set.Icc a b) := by
    apply ((g_continuousOn ha).neg.congr ?_).integrableOn_Icc
    intro t ht
    exact (w_hasDerivAt (ha.trans ht.1)).deriv
  have h := sum_mul_eq_sub_sub_integral_mul ArithmeticFunction.vonMangoldt
    (show 0 ≤ a by linarith only [ha]) hab hdiff hderiv
  rw [← intervalIntegral.integral_of_le hab] at h
  simp_rw [← psi_prefix] at h
  have hw (n : ℕ) : harmonicWeight n = w n * ArithmeticFunction.vonMangoldt n := by
    dsimp only [harmonicWeight, w]
    ring
  have hneg : (∫ t in a..b, deriv w t * Chebyshev.psi t) = -(∫ t in a..b, Chebyshev.psi t * g t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    change deriv w t * Chebyshev.psi t = -(Chebyshev.psi t * g t)
    rw [(w_hasDerivAt (ha.trans ht.1)).deriv]
    ring
  have hi : IntervalIntegrable (fun t => Chebyshev.psi t * g t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have hgi : IntegrableOn g (Set.Icc a b) volume := (g_continuousOn ha).integrableOn_Icc
    have hsi := integrableOn_mul_sum_Icc (m := 0) ArithmeticFunction.vonMangoldt
      (show 0 ≤ a by linarith only [ha]) hgi
    simpa only [← psi_prefix, mul_comm] using hsi
  have hbase := GoldbachMertensSmooth.baseline ha hab
  change b * w b - a * w a + (∫ t in a..b, t * g t) = _ at hbase
  have hsub : (∫ t in a..b, (Chebyshev.psi t - t) * g t) =
      (∫ t in a..b, Chebyshev.psi t * g t) - (∫ t in a..b, t * g t) := by
    simp only [sub_mul]
    exact intervalIntegral.integral_sub hi (GoldbachMertensSmooth.baseline_integrable ha hab)
  simp_rw [hw]
  rw [hsub]
  rw [hneg] at h
  linarith only [h, hbase]

private theorem prime_sum_increment {a b : ℝ} (hab : a ≤ b) :
    (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1 / (p : ℝ)) = primeSum b - primeSum a := by
  unfold primeSum
  have eq : (Ioc 0 ⌊b⌋₊).filter Nat.Prime =
      (Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
  have hd := (Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
    (filter_subset Nat.Prime (Ioc 0 ⌊a⌋₊)) (filter_subset Nat.Prime (Ioc ⌊a⌋₊ ⌊b⌋₊))
  rw [eq, sum_union hd]
  ring

private theorem decay :
    Tendsto (fun b : ℝ => (1 / 20 : ℝ) * (1 / Real.sqrt b) *
      (1 / log b + 1 / (log b) ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun b : ℝ => 1 / Real.sqrt b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h2 : Tendsto (fun b : ℝ => 1 / log b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h3 : Tendsto (fun b : ℝ => 1 / (log b) ^ 2) atTop (𝓝 0) := by
    have h := h2.mul h2
    simp only [mul_zero] at h
    exact h.congr fun b => by ring
  simpa using ((tendsto_const_nhds (x := (1 / 20 : ℝ))).mul h1).mul (h2.add h3)

/-- Lower bound for the strict prime sum at any real endpoint. Every member of
the finite set contributes exactly its reciprocal prime-power weight. -/
theorem strict_lower_with_powers {u : ℝ} (hu : (10 : ℝ) ^ 9 ≤ u)
    (hpsi : u - Chebyshev.psi u ≤ 0.94 * Real.sqrt u)
    (P : Finset (ℕ × ℕ))
    (valid : ∀ z ∈ P, z.1.Prime ∧ 2 ≤ z.2 ∧ u < ((z.1 ^ z.2 : ℕ) : ℝ)) :
    -(0.94 + 0.0525) / (Real.sqrt u * log u) - 1 / u +
        (∑ z ∈ P, 1 / ((z.2 : ℝ) * (z.1 : ℝ) ^ z.2)) ≤
      strictSum u - log (log u) - mertensConstant := by
  have hu2 : 2 ≤ u := by linarith only [hu]
  have hu0 : 0 < u := by linarith only [hu2]
  have hln : 0 < log u := log_pos (by linarith only [hu2])
  have hpos := Real.sqrt_pos.mpr hu0
  have hsmall : -0.94 / (Real.sqrt u * log u) ≤ (Chebyshev.psi u - u) * w u := by
    calc
      _ = -(0.94 * Real.sqrt u) / ((Real.sqrt u * Real.sqrt u) * log u) := by
        field_simp [hpos.ne', hln.ne']
      _ = -(0.94 * Real.sqrt u) / (u * log u) := by rw [Real.mul_self_sqrt hu0.le]
      _ ≤ (Chebyshev.psi u - u) / (u * log u) := by
        exact div_le_div_of_nonneg_right (by linarith only [hpsi]) (mul_pos hu0 hln).le
      _ = _ := by rw [w]; ring
  have hlarge {b : ℝ} (hb : u ≤ b) :
      (Chebyshev.psi b - b) * w b ≤ (log 4 + 4) / log b := by
    have hb0 := hu0.trans_le hb
    have hlb := hln.trans_le (log_le_log hu0 hb)
    rw [w, ← div_eq_mul_one_div, div_le_div_iff₀ (mul_pos hb0 hlb) hlb]
    have hψb := Chebyshev.psi_le_const_mul_self hb0.le
    exact (mul_le_mul_of_nonneg_right ((sub_le_self _ hb0.le).trans hψb) hlb.le).trans_eq (by ring)
  have hE : Tendsto E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp E₂p.bound'
  have hinv : Tendsto (fun b : ℝ => (log 4 + 4) / log b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlim := (hE.sub hinv).sub decay
  simp only [sub_zero] at hlim
  apply sub_nonneg.mp
  apply le_of_tendsto hlim
  let last := P.sup (fun z => z.1 ^ z.2)
  filter_upwards [eventually_ge_atTop u, eventually_ge_atTop (last : ℝ)] with b hub hlast
  have hcor := finite_powers_credit ⌊u⌋₊ ⌊b⌋₊ P (fun z hz => by
    obtain ⟨hp, hk, hgt⟩ := valid z hz
    have hlow : (⌊u⌋₊ : ℝ) < ((z.1 ^ z.2 : ℕ) : ℝ) := (Nat.floor_le hu0.le).trans_lt hgt
    exact ⟨hp, hk, mem_Ioc.mpr ⟨by exact_mod_cast hlow,
      (Finset.le_sup (f := fun z : ℕ × ℕ => z.1 ^ z.2) hz).trans (Nat.le_floor hlast)⟩⟩)
  rw [prime_sum_increment hub] at hcor
  have hinc := harmonic_increment hu2 hub
  have htail := (abs_le.mp (Analytic.psi_tail_integral_abs_bound hu hub)).2
  change (∫ t in u..b, (Chebyshev.psi t - t) * g t) ≤ _ at htail
  have hbias : E₂p b = primeSum b - log (log b) - mertensConstant := by
    rw [constant_eq]; rfl
  rw [hbias]
  linear_combination hcor + hinc + hsmall + strict_endpoint u hu0 + htail + hlarge hub

#print axioms strict_lower_with_powers
end
end MertensGrid.Abel
