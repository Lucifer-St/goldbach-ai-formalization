import Mathlib

/-
  Antipodal Walsh stability: endpoint formulas and necessary consequences.
  The bound on total variation is a hypothesis here. This is not a proof
  of the conjectured stability inequality.
-/

open Finset Filter MeasureTheory
open scoped Topology BigOperators Classical
namespace WalshEndpoints
noncomputable section

def euler (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 else 1

def C₂ : ℝ := ∏' p : ℕ, euler p

def model (N : ℕ) : ℝ := C₂ *
  (∏ p ∈ ((Finset.Icc 3 N).filter (fun p : ℕ => p.Prime ∧ p ∣ N)),
    ((p : ℝ) - 1) / ((p : ℝ) - 2))

def f (x : ℕ) : ℝ := if (2*x+1).Prime then Real.log (2*x+1 : ℝ) / 2 else 0

def same (k x y : ℕ) :=
  ((Finset.range k).filter (fun j => x.testBit j = y.testBit j)).card

def noise (k x y : ℕ) (z : ℝ) :=
  ((1 + z) / 2) ^ (same k x y) * ((1 - z) / 2) ^ (k - same k x y)

def expectation (k : ℕ) (w : ℕ → ℕ → ℝ) (z : ℝ) :=
  (∑ x ∈ Finset.range (2 ^ k), ∑ y ∈ Finset.range (2 ^ k),
    noise k x y z * w x y) / ((2 : ℝ) ^ k)

def A (k : ℕ) := expectation k (fun x y => f x * f y)
def B (k : ℕ) := expectation k (fun x y => model (2*x+2*y+2))

def variation (k : ℕ) : ℝ :=
  ∫ z in (-1:ℝ)..0, |deriv (A k) z - deriv (B k) z|

def stable : Prop := ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → variation k ≤ C₂/4

def flip (k x : ℕ) := 2^k - (x+1)


lemma flip_lt {k x : ℕ} (hx : x < 2^k) : flip k x < 2^k := by
  unfold flip; omega

lemma no_same_iff {k x y : ℕ} (hx : x < 2^k) (hy : y < 2^k) :
    same k x y = 0 ↔ y = flip k x := by
  rw [same,card_eq_zero,filter_eq_empty_iff]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · have hn := h (mem_range.mpr hi)
      rw [flip, Nat.testBit_two_pow_sub_succ hx]
      simp only [hi,decide_true,Bool.true_and]
      exact Bool.eq_not_of_ne (Ne.symm hn)
    · have hle : 2^k ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)
      rw [Nat.testBit_lt_two_pow (hy.trans_le hle),
          Nat.testBit_lt_two_pow ((flip_lt hx).trans_le hle)]
  · rintro rfl i hi
    rw [flip,Nat.testBit_two_pow_sub_succ hx]
    simp [mem_range.mp hi]

lemma noise_negative {k x y : ℕ} (hx : x < 2^k) (hy : y < 2^k) :
    noise k x y (-1) = if y = flip k x then 1 else 0 := by
  by_cases h : same k x y = 0
  · rw [noise,h,ite_eq_left ((no_same_iff hx hy).mp h)]
    norm_num
  · have hne := mt (no_same_iff hx hy).mpr h
    norm_num [noise,zero_pow h,hne]

lemma negative (k : ℕ) (w : ℕ → ℕ → ℝ) :
    expectation k w (-1) = (∑ x ∈ range (2^k), w x (flip k x)) / (2:ℝ)^k := by
  unfold expectation
  congr 1
  apply sum_congr rfl
  intro x hx
  have hx' := mem_range.mp hx
  rw [sum_eq_single_of_mem (flip k x) (mem_range.mpr (flip_lt hx'))]
  · simp [noise_negative hx' (flip_lt hx')]
  · intro y hy hne
    simp [noise_negative hx' (mem_range.mp hy),hne]

lemma A_neg (k : ℕ) :
    A k (-1) = (∑ x ∈ range (2^k), f x * f (flip k x)) / (2:ℝ)^k :=
  negative _ _

lemma model_two_pow (k : ℕ) : model (2^k) = C₂ := by
  have hem : (Icc 3 (2^k)).filter (fun p : ℕ => p.Prime ∧ p ∣ 2^k) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro p hp hh
    have hp₂ := hh.1.dvd_of_dvd_pow hh.2
    have he := (Nat.prime_dvd_prime_iff_eq hh.1 Nat.prime_two).mp hp₂
    have h₃ := (mem_Icc.mp hp).1
    omega
  simp only [model,hem,prod_empty,mul_one]

lemma B_neg (k : ℕ) : B k (-1) = C₂ := by
  rw [B,negative]
  have ht (x : ℕ) (hx : x ∈ range (2^k)) : 2*x+2*flip k x+2=2^(k+1) := by
    have h := mem_range.mp hx
    rw [pow_succ]
    unfold flip
    omega
  calc
    _ = (∑ _x ∈ range (2^k), C₂) / (2:ℝ)^k := by
      congr 1
      exact sum_congr rfl (fun x hx => by rw [ht x hx,model_two_pow])
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      push_cast
      field_simp

lemma noise_zero (k x y : ℕ) : noise k x y 0 = 1 / (2:ℝ)^k := by
  have h : same k x y ≤ k := (card_filter_le _ _).trans_eq (card_range _)
  rw [noise,add_zero,sub_zero,← pow_add,Nat.add_sub_of_le h,div_pow,one_pow]

lemma zero (k : ℕ) (w : ℕ → ℕ → ℝ) :
    expectation k w 0 =
      (∑ x ∈ range (2^k), ∑ y ∈ range (2^k), w x y) / ((2:ℝ)^k)^2 := by
  unfold expectation
  simp_rw [noise_zero,← mul_sum]
  field_simp

lemma A_zero (k : ℕ) : A k 0 = ((∑ x ∈ range (2^k), f x)/(2:ℝ)^k)^2 := by
  rw [A,zero,div_pow,sq (∑ x ∈ range (2^k), f x),sum_mul]
  simp_rw [mul_sum]


lemma smooth (k : ℕ) (w : ℕ → ℕ → ℝ) : ContDiff ℝ 1 (expectation k w) := by
  unfold expectation noise
  fun_prop

lemma endpoint_gap (k : ℕ) :
    |(A k 0 - B k 0) - (A k (-1) - C₂)| ≤ variation k := by
  let F : ℝ → ℝ := A k - B k
  have hA : ContDiff ℝ 1 (A k) := smooth _ _
  have hB : ContDiff ℝ 1 (B k) := smooth _ _
  have hF : ContDiff ℝ 1 F := hA.sub hB
  have hdiff : deriv F = fun z => deriv (A k) z - deriv (B k) z := by
    funext z
    exact deriv_sub (hA.differentiable one_ne_zero z) (hB.differentiable one_ne_zero z)
  have ht := intervalIntegral.integral_deriv_eq_sub' (a:=(-1:ℝ)) (b:=0) F rfl
    (fun z _ => hF.differentiable one_ne_zero z) (hF.continuous_deriv le_rfl).continuousOn
  have hh := intervalIntegral.norm_integral_le_integral_norm (f:=deriv F)
    (μ:=volume) (show (-1:ℝ) ≤ 0 by norm_num)
  rw [ht,Real.norm_eq_abs,hdiff] at hh
  change |(A k 0 - B k 0) - (A k (-1) - B k (-1))| ≤ _ at hh
  rw [B_neg] at hh
  simpa only [variation,Real.norm_eq_abs] using hh


lemma sum_f {m : ℕ} (hm : 0 < m) :
    (∑ x ∈ range m, f x) =
      (Chebyshev.theta ((2*m:ℕ):ℝ) - Real.log 2)/2 := by
  let P := (range m).filter fun x => (2*x+1).Prime
  let j : ℕ → ℕ := fun x => 2*x+1
  have hij : Function.Injective j := by intro x y h; unfold j at h; omega
  have hx : Nat.primesLE (2*m) = insert 2 (P.image j) := by
    ext p
    rw [Nat.mem_primesLE,mem_insert,mem_image]
    constructor
    · rintro ⟨hle,hp⟩
      rcases hp.eq_two_or_odd with h|h
      · exact Or.inl h
      · have he : 2*(p/2)+1=p := by omega
        refine Or.inr ⟨p/2, mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,he⟩
        rwa [he]
    · rintro (rfl|⟨x,hx,rfl⟩)
      · exact ⟨by omega,Nat.prime_two⟩
      · obtain ⟨hx, hp⟩ := mem_filter.mp hx
        have h := mem_range.mp hx
        exact ⟨by unfold j; omega,hp⟩
  have hne : 2 ∉ P.image j := by
    intro h
    obtain ⟨x,_,he⟩ := mem_image.mp h
    unfold j at he
    omega
  have hsum : (∑ x ∈ range m, f x) = (∑ x ∈ P, Real.log (j x:ℝ))/2 := by
    rw [Finset.sum_div]
    unfold P
    rw [sum_filter]
    exact sum_congr rfl (fun x _ => by simp [j,f])
  rw [hsum,Chebyshev.theta_eq_sum_primesLE_log,hx,sum_insert hne,
    sum_image hij.injOn,Nat.cast_ofNat,add_sub_cancel_left]

lemma tend_A : Tendsto (fun k : ℕ => A k 0) atTop (𝓝 1) := by
  let n (k : ℕ) : ℝ := ((2*2^k:ℕ):ℝ)
  have ht : Tendsto n atTop atTop := by
    have h := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ)<2 by decide)
    apply (tendsto_natCast_atTop_atTop (R:=ℝ)).comp
    exact tendsto_atTop_mono (fun k => (show 2^k ≤ 2*2^k from by omega)) h
  have hθ := Chebyshev.tendsto_theta_div_atTop.comp ht
  have h₂ : Tendsto (fun k => Real.log 2/n k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hw := (hθ.sub h₂).pow 2
  rw [sub_zero,one_pow] at hw
  apply hw.congr'
  filter_upwards with k
  change (Chebyshev.theta (n k) / n k - Real.log 2 / n k)^2 = _
  rw [A_zero,sum_f (by positivity),← sub_div]
  unfold n
  push_cast
  ring


lemma euler_pos (p : ℕ) : 0 < euler p := by
  unfold euler
  split
  next h =>
    have ht : (2:ℝ) < p := by exact_mod_cast h.2
    have hl : 1 < ((p:ℝ)-1)^2 := by nlinarith
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hl)
  · exact one_pos

lemma euler_le (p : ℕ) : euler p ≤ 1 := by
  unfold euler
  split
  · exact sub_le_self _ (by positivity)
  · exact le_rfl

lemma euler_summable : Summable (fun p : ℕ => Real.log (euler p)) := by
  have hs : Summable (fun p : ℕ => 1 - euler p) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun n => sub_nonneg.mpr (euler_le _)) ?_
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    intro n
    unfold euler
    split
    · simp
    · simp
  have hh := Real.summable_log_one_add_of_summable hs.neg
  simpa using hh

theorem C₂_pos : 0 < C₂ := by
  rw [C₂,← Real.rexp_tsum_eq_tprod euler_pos euler_summable]
  exact Real.exp_pos _

lemma C₂_le (u : Finset ℕ) : C₂ ≤ ∏ p ∈ u, euler p := by
  have hp : Multipliable euler := Real.multipliable_of_summable_log euler_pos euler_summable
  apply le_of_tendsto hp.hasProd
  filter_upwards [eventually_ge_atTop u] with v hv
  exact prod_le_prod_of_subset_of_le_one₀ hv (fun p _ => (euler_pos p).le) (fun p _ _ => euler_le p)


def rem (d n : ℕ) : ℝ := (n%d:ℕ)

lemma tick (d n : ℕ) :
    (d:ℝ) * (if d ∣ n+1 then 1 else 0) = 1 + (rem d n-rem d (n+1)) := by
  have h₁ := Nat.div_add_mod (n+1) d
  have h₀ := Nat.div_add_mod n d
  rw [Nat.succ_div,Nat.mul_add] at h₁
  have hc : d * (if d ∣ n+1 then 1 else 0) + (n+1)%d = 1 + n%d := by omega
  have hc' : (d:ℝ) * (if d ∣ n+1 then 1 else 0) + rem d (n+1) = 1 + rem d n := by
    unfold rem
    exact_mod_cast hc
  linarith

def mass (d m t : ℕ) : ℝ := ∑ j ∈ range m, rem d (t+j)

lemma mass_shift (d m t : ℕ) :
    mass d m t - mass d m 0 =
      ∑ i ∈ range t, (rem d (m+i) - rem d i) := by
  have h := sum_range_add (rem d) t m
  rw [Nat.add_comm t m,sum_range_add] at h
  unfold mass
  simp only [zero_add,sum_sub_distrib]
  linarith

lemma mass_period (d m t : ℕ) : mass d m t = mass d m (t%d) := by
  unfold mass
  apply sum_congr rfl
  intro i _
  unfold rem
  rw [Nat.mod_add_mod]

lemma mass_defect {d : ℕ} (hd : 0 < d) (m : ℕ) :
    mass d m m - mass d m 0 = ((min (m%d) (d-(m%d)) : ℕ):ℝ)^2 := by
  let r := m%d
  have hr : r < d := Nat.mod_lt _ hd
  rw [mass_period d m m,mass_shift]
  change (∑ i ∈ range r, (rem d (m+i)-rem d i)) = ((min r (d-r):ℕ):ℝ)^2
  by_cases hsmall : r ≤ d-r
  · rw [min_eq_left hsmall]
    calc
      _ = ∑ _i ∈ range r, (r:ℝ) := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        have he : (m+i)%d = r+i := by
          rw [← Nat.mod_add_mod]
          exact Nat.mod_eq_of_lt (by change r+i < d; omega)
        unfold rem
        rw [he,Nat.mod_eq_of_lt (by omega : i<d),Nat.cast_add,add_sub_cancel_right]
      _ = _ := by simp [sq]
  · rw [min_eq_right (by omega)]
    have hsum : (∑ i ∈ range d, (rem d (m+i)-rem d i)) = 0 := by
      rw [← mass_shift,mass_period d m d,Nat.mod_self,sub_self]
    have htail : (∑ i ∈ Ico r d, (rem d (m+i)-rem d i)) = -((d-r:ℕ):ℝ)^2 := by
      calc
        _ = ∑ _i ∈ Ico r d, -((d-r:ℕ):ℝ) := by
          apply sum_congr rfl
          intro i hi
          obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
          have he : (m+i)%d = r+i-d := by
            rw [← Nat.mod_add_mod]
            change (r+i)%d = r+i-d
            rw [Nat.mod_eq_sub_mod (by omega : d ≤ r+i),Nat.mod_eq_of_lt (by omega : r+i-d<d)]
          unfold rem
          rw [he,Nat.mod_eq_of_lt hi₂,Nat.cast_sub (by omega : d≤r+i),
              Nat.cast_add,Nat.cast_sub hr.le]
          ring
        _ = _ := by simp [Nat.card_Ico,sq]
    have he := sum_range_add_sum_Ico (fun i => rem d (m+i)-rem d i) hr.le
    linarith

theorem exact_rectangle {d : ℕ} (hd : 0 < d) (m : ℕ) :
    (d:ℝ) * (∑ x ∈ range m, ∑ y ∈ range m, if d ∣ x+y+1 then (1:ℝ) else 0) =
      (m:ℝ)^2 - ((min (m%d) (d-(m%d)):ℕ):ℝ)^2 := by
  have hi (x : ℕ) :
      (d:ℝ) * (∑ y ∈ range m, if d ∣ x+y+1 then (1:ℝ) else 0) =
        (m:ℝ) + (rem d x - rem d (m+x)) := by
    rw [mul_sum]
    simp_rw [tick]
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
    have ht := sum_range_sub' (fun y => rem d (x+y)) m
    simp only [Nat.add_zero,← Nat.add_assoc] at ht
    rw [ht,Nat.add_comm m x]
  rw [mul_sum]
  simp_rw [hi]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_sub_distrib]
  have hrect := mass_defect hd m
  unfold mass at hrect
  simp only [zero_add] at hrect
  linarith


def good (u : Finset ℕ) : Prop := ∀ p ∈ u, p.Prime ∧ 2 < p

def weight (p : ℕ) : ℝ := 1 / ((p:ℝ)-2)

def dval (s : Finset ℕ) : ℕ := ∏ p ∈ s, p
def wval (s : Finset ℕ) : ℝ := ∏ p ∈ s, weight p

def primes (m : ℕ) := (Icc 3 (4*m)).filter Nat.Prime

lemma primes_good (m : ℕ) : good (primes m) := by
  intro p hp
  obtain ⟨h,hp⟩ := mem_filter.mp hp
  exact ⟨hp,(mem_Icc.mp h).1⟩

lemma good.below {u s : Finset ℕ} (h : good u) (hs : s ∈ u.powerset) : good s :=
  fun p hp => h p (mem_powerset.mp hs hp)

lemma good.dpos {s : Finset ℕ} (h : good s) : 0 < dval s :=
  prod_pos (fun p hp => (h p hp).1.pos)

lemma good.wpos {s : Finset ℕ} (h : good s) : 0 < wval s := by
  apply prod_pos
  intro p hp
  exact one_div_pos.mpr (sub_pos.mpr (by exact_mod_cast (h p hp).2))

lemma good.dvd_iff {s : Finset ℕ} (h : good s) (n : ℕ) :
    (∀ p ∈ s, p ∣ n) ↔ dval s ∣ n := by
  unfold dval
  constructor
  · intro hh
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      have h' : good s := fun q hq => h q (mem_insert_of_mem hq)
      have hps : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.Coprime.prod_right
        exact fun q hq => (Nat.coprime_primes (h p (mem_insert_self _ _)).1
          (h' q hq).1).mpr (by rintro rfl; contradiction)
      rw [prod_insert hp]
      exact hps.mul_dvd_of_dvd_of_dvd (hh p (mem_insert_self _ _))
        (ih h' (fun q hq => hh q (mem_insert_of_mem hq)))
  · exact fun hn p hp => (Finset.dvd_prod_of_mem (fun q => q) hp).trans hn

def term (s : Finset ℕ) (x y : ℕ) : ℝ :=
  wval s * (if dval s ∣ x+y+1 then 1 else 0)

def sectionSum (u : Finset ℕ) (x y : ℕ) := ∑ s ∈ u.powerset, term s x y

lemma section_eq {u : Finset ℕ} (hu : good u) (x y : ℕ) :
    (∏ p ∈ u, (1 + (if p ∣ x+y+1 then weight p else 0))) = sectionSum u x y := by
  rw [prod_one_add]
  apply sum_congr rfl
  intro s hs
  rw [prod_ite_zero]
  simp only [(hu.below hs).dvd_iff,term,wval,mul_ite,mul_one,mul_zero]

lemma model_expand {m x y : ℕ} (hx : x < m) (hy : y < m) :
    model (2*x+2*y+2) = C₂ * sectionSum (primes m) x y := by
  let N := 2*x+2*y+2
  have ht : ((Icc 3 N).filter fun p : ℕ => p.Prime ∧ p ∣ N) =
      (primes m).filter (fun p => p ∣ x+y+1) := by
    ext p
    simp only [primes,mem_filter,mem_Icc]
    have he : N = 2*(x+y+1) := by unfold N; omega
    constructor
    · rintro ⟨⟨h3,hle⟩,hp,hdiv⟩
      rw [he] at hdiv
      refine ⟨⟨⟨h3,by unfold N at hle; omega⟩,hp⟩,?_⟩
      exact (hp.dvd_mul.mp hdiv).resolve_left
        (fun h₂ => by have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h₂; omega)
    · rintro ⟨⟨⟨h3,_⟩,hp⟩,hdiv⟩
      have hd : p ∣ N := by rw [he]; exact dvd_mul_of_dvd_right hdiv _
      exact ⟨⟨h3,Nat.le_of_dvd (by unfold N;omega) hd⟩,hp,hd⟩
  rw [model,← section_eq (primes_good m) x y]
  change C₂ * (∏ p ∈ ((Icc 3 N).filter (fun p => p.Prime ∧ p ∣ N)), _) = _
  rw [ht,prod_filter]
  congr 1
  apply prod_congr rfl
  intro p hp
  have hp' : (2:ℝ) < p := by exact_mod_cast (primes_good m p hp).2
  by_cases h : p ∣ x+y+1
  · simp only [h,↓reduceIte,weight]
    have hne : (p:ℝ)-2 ≠ 0 := by linarith
    field_simp
    ring
  · simp [h]

lemma euler_cancel {p : ℕ} (hp : p.Prime ∧ 2 < p) :
    euler p * (1 + weight p / (p:ℝ)) = 1 := by
  have hp' : (2:ℝ)<p := by exact_mod_cast hp.2
  have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
  have h₂ : (p:ℝ)-2 ≠ 0 := by linarith
  have h₃ : (p:ℝ) ≠ 0 := by linarith
  rw [euler,ite_eq_left hp,weight]
  field_simp
  ring

lemma section_main {u : Finset ℕ} (hu : good u) :
    (∏ p ∈ u, euler p) * (∑ s ∈ u.powerset, wval s / (dval s:ℝ)) = 1 := by
  have hsum : (∑ s ∈ u.powerset, wval s / (dval s:ℝ)) =
      ∏ p ∈ u, (1 + weight p / (p:ℝ)) := by
    rw [prod_one_add]
    apply sum_congr rfl
    intro s _
    rw [wval,dval,Nat.cast_prod,prod_div_distrib]
  rw [hsum,← prod_mul_distrib]
  exact prod_eq_one (fun p hp => euler_cancel (hu p hp))

def deficit (m : ℕ) (s : Finset ℕ) : ℝ :=
  wval s / (dval s:ℝ) * ((min (m%dval s) (dval s-(m%dval s)):ℕ):ℝ)^2

lemma section_rectangle {u : Finset ℕ} (hu : good u) (m : ℕ) :
    (∑ x ∈ range m, ∑ y ∈ range m, sectionSum u x y) =
      (∑ s ∈ u.powerset, wval s / (dval s:ℝ)) * (m:ℝ)^2 -
        ∑ s ∈ u.powerset, deficit m s := by
  unfold sectionSum
  have hswap (x : ℕ) : (∑ y ∈ range m, ∑ s ∈ u.powerset, term s x y) =
      ∑ s ∈ u.powerset, ∑ y ∈ range m, term s x y := sum_comm
  simp_rw [hswap]
  rw [sum_comm,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro s hs
  have hd := (hu.below hs).dpos
  have hn : (dval s:ℝ) ≠ 0 := by positivity
  simp only [term,← mul_sum,deficit]
  have he := exact_rectangle hd m
  rw [← mul_sub,← he]
  field_simp

theorem B_zero_le (k : ℕ) : B k 0 ≤ 1 := by
  let m := 2^k
  let u := primes m
  have hu : good u := primes_good m
  have hm : 0 < m := by unfold m; positivity
  have ht : (∑ x ∈ range m, ∑ y ∈ range m, model (2*x+2*y+2)) =
      C₂ * (∑ x ∈ range m, ∑ y ∈ range m, sectionSum u x y) := by
    simp only [mul_sum]
    refine sum_congr rfl (fun x hx => sum_congr rfl fun y hy => ?_)
    exact model_expand (mem_range.mp hx) (mem_range.mp hy)
  have hdef : 0 ≤ ∑ s ∈ u.powerset, deficit m s := by
    apply sum_nonneg
    intro s hs
    have hw := (hu.below hs).wpos
    unfold deficit
    positivity
  have hsum : 0 ≤ ∑ s ∈ u.powerset, wval s / (dval s:ℝ) :=
    sum_nonneg (fun s hs => div_nonneg (hu.below hs).wpos.le (Nat.cast_nonneg _))
  have hi := (mul_le_mul_of_nonneg_right (C₂_le u) hsum).trans_eq (section_main hu)
  rw [B,zero]
  change (∑ x ∈ range m, ∑ y ∈ range m, model (2*x+2*y+2)) / ((2:ℝ)^k)^2 ≤ 1
  rw [ht,section_rectangle hu,div_le_one (by positivity)]
  calc
    _ ≤ C₂ * ((∑ s ∈ u.powerset, wval s / (dval s:ℝ)) * (m:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hdef) C₂_pos.le
    _ ≤ 1 * (m:ℝ)^2 := by rw [← mul_assoc]; gcongr
    _ = _ := by simp [m]


/-- Quantitative necessary condition, valid pointwise rather than just in the limit. -/
theorem forced_endpoint (k : ℕ) :
    A k 0 - 1 + C₂ - variation k ≤ A k (-1) := by
  have h := (abs_le.mp (endpoint_gap k)).2
  linarith [B_zero_le k]

theorem weighted_lower (hs : stable) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 3*C₂/4-ε ≤ A k (-1) := by
  obtain ⟨a,_,ha⟩ := hs
  filter_upwards [eventually_ge_atTop a,
    tend_A.eventually (lt_mem_nhds (show 1-ε < (1:ℝ) from by linarith))] with k hk h
  have hw : 1-ε < A k 0 := h
  linarith only [hw,ha k hk,forced_endpoint k]

def rep (k : ℕ) := (range (2^k)).filter fun x =>
  Nat.Prime (2*x+1) ∧ Nat.Prime (2*flip k x+1)

lemma log_top {k x : ℕ} (hx : x < 2^k) :
    0 ≤ Real.log (2*x+1:ℝ) ∧ Real.log (2*x+1:ℝ) ≤ Real.log (2^(k+1):ℝ) := by
  have h : (2*(x:ℝ)+1) ≤ 2^(k+1) := by
    exact_mod_cast (show 2*x+1 ≤ 2^(k+1) from by rw [pow_succ];omega)
  exact ⟨Real.log_nonneg (by linarith [Nat.cast_nonneg x (α:=ℝ)]),
    Real.log_le_log (by positivity) h⟩

lemma rep_upper (k : ℕ) :
    4*(2:ℝ)^k*A k (-1) ≤ ((rep k).card:ℝ)*Real.log (2^(k+1):ℝ)^2 := by
  rw [A_neg]
  have hk : 0 < (2:ℝ)^k := by positivity
  rw [show 4*(2:ℝ)^k * ((∑ x ∈ range (2^k), f x * f (flip k x)) / (2:ℝ)^k) =
      4 * (∑ x ∈ range (2^k), f x * f (flip k x)) by field_simp]
  rw [mul_sum]
  rw [← nsmul_eq_mul,← sum_const,rep,sum_filter]
  refine sum_le_sum fun x hx => ?_
  have hx' := mem_range.mp hx
  have h₁ := log_top hx'
  have h₂ := log_top (flip_lt hx')
  by_cases hp : (2*x+1).Prime <;> by_cases hq : (2*flip k x+1).Prime
  · simp only [f,hp,hq,↓reduceIte,and_self,sq]
    have hh := mul_le_mul h₁.2 h₂.2 h₂.1 (h₁.1.trans h₁.2)
    linarith
  all_goals simp [f,hp,hq]

theorem many_representations (hs : stable) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (3*C₂-ε)*(2:ℝ)^k ≤
      ((rep k).card:ℝ)*Real.log (2^(k+1):ℝ)^2 := by
  filter_upwards [weighted_lower hs (show 0<ε/4 from by positivity)] with k hk
  apply le_trans _ (rep_upper k)
  linarith only [mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (2:ℝ)^k)]

theorem power_of_two_goldbach (hs : stable) :
    ∀ᶠ k : ℕ in atTop, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=2^(k+1) := by
  filter_upwards [many_representations hs C₂_pos] with k hk
  have hpos : 0 < ((rep k).card:ℝ)*Real.log (2^(k+1):ℝ)^2 :=
    lt_of_lt_of_le (mul_pos (by linarith only [C₂_pos]) (by positivity)) hk
  have hh : (rep k).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hpos
    simp at hpos
  obtain ⟨x,hx⟩ := hh
  obtain ⟨hx,hp,hq⟩ := mem_filter.mp hx
  refine ⟨_,_,hp,hq,?_⟩
  have hx' := mem_range.mp hx
  rw [pow_succ]
  unfold flip
  omega


end
end WalshEndpoints


open Finset Filter MeasureTheory
open scoped Topology BigOperators Classical
namespace WalshEndpoints
noncomputable section

/-- The named hypothesis is definitionally the frozen proposition. -/
theorem frozen_iff : stable ↔ (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then
      (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let model : ℕ → ℝ := fun N => C₂ *
      (∏ p ∈ ((Finset.Icc 3 N).filter (fun p : ℕ => p.Prime ∧ p ∣ N)),
        ((p : ℝ) - 1) / ((p : ℝ) - 2))
    let f : ℕ → ℝ := fun x => if (2*x+1).Prime then Real.log (2*x+1 : ℝ) / 2 else 0
    let same : ℕ → ℕ → ℕ → ℕ := fun k x y =>
      ((Finset.range k).filter (fun j => x.testBit j = y.testBit j)).card
    let noise : ℕ → ℕ → ℕ → ℝ → ℝ := fun k x y z =>
      ((1 + z) / 2) ^ (same k x y) * ((1 - z) / 2) ^ (k - same k x y)
    let expectation : ℕ → (ℕ → ℕ → ℝ) → ℝ → ℝ := fun k w z =>
      (∑ x ∈ Finset.range (2 ^ k), ∑ y ∈ Finset.range (2 ^ k),
        noise k x y z * w x y) / ((2 : ℝ) ^ k)
    let A : ℕ → ℝ → ℝ := fun k => expectation k (fun x y => f x * f y)
    let B : ℕ → ℝ → ℝ := fun k => expectation k (fun x y => model (2*x+2*y+2))
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      intervalIntegral (fun z : ℝ => |deriv (A k) z - deriv (B k) z|)
        (-1) 0 MeasureTheory.volume ≤ C₂ / 4) := Iff.rfl


def truncMain (u : Finset ℕ) := ∑ s ∈ u.powerset, wval s / (dval s:ℝ)
def cost (u : Finset ℕ) := ∑ s ∈ u.powerset, wval s / (dval s:ℝ) * (dval s:ℝ)^2

lemma cost_bound {u : Finset ℕ} (hu : good u) (m : ℕ) :
    (∑ s ∈ u.powerset, deficit m s) ≤ cost u := by
  apply sum_le_sum
  intro s hs
  unfold deficit
  have h := hu.below hs
  have hd := h.dpos
  apply mul_le_mul_of_nonneg_left _ (div_nonneg h.wpos.le (by positivity))
  apply pow_le_pow_left₀ (by positivity)
  exact Nat.cast_le.mpr (le_trans (min_le_left _ _) (Nat.mod_lt m hd).le)

lemma section_mono {u v : Finset ℕ} (hv : good v) (h : u ⊆ v) (x y : ℕ) :
    sectionSum u x y ≤ sectionSum v x y := by
  apply sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr h)
  intro s hs _
  unfold term
  apply mul_nonneg (hv.below hs).wpos.le
  split <;> norm_num

lemma trunc_lower {k l : ℕ} (hle : l ≤ 2^k) :
    C₂ * truncMain (primes l) - C₂ * cost (primes l) / ((2:ℝ)^k)^2 ≤ B k 0 := by
  let m := 2^k
  let u := primes l
  have hu : good u := primes_good l
  have hs : u ⊆ primes m := by
    intro p hp
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h).1,
      le_trans (mem_Icc.mp h).2 (Nat.mul_le_mul_left 4 hle)⟩,hp⟩
  have hr : C₂ * ((∑ x ∈ range m, ∑ y ∈ range m, sectionSum u x y)) ≤
      ∑ x ∈ range m, ∑ y ∈ range m, model (2*x+2*y+2) := by
    simp only [mul_sum]
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y hy
    rw [model_expand (mem_range.mp hx) (mem_range.mp hy)]
    exact mul_le_mul_of_nonneg_left (section_mono (primes_good m) hs x y) C₂_pos.le
  rw [section_rectangle hu] at hr
  have he := mul_le_mul_of_nonneg_left
    (sub_le_sub_left (cost_bound hu m) (truncMain u*(m:ℝ)^2)) C₂_pos.le
  have hm : (m:ℝ) = (2:ℝ)^k := by simp [m]
  rw [B,zero]
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_trans _ (he.trans hr)
  rw [hm]
  change (C₂ * truncMain u - C₂ * cost u / ((2:ℝ)^k)^2) * ((2:ℝ)^k)^2 ≤ _
  exact le_of_eq (by field_simp)

lemma tend_trunc :
    Tendsto (fun l : ℕ => C₂ * truncMain (primes l)) atTop (𝓝 1) := by
  have hm : Multipliable euler := Real.multipliable_of_summable_log euler_pos euler_summable
  have ht : Tendsto (fun l : ℕ => 4*l+1) atTop atTop :=
    tendsto_atTop_mono (fun l => show id l ≤ 4*l+1 from by change l ≤ _; omega) tendsto_id
  have ht' : Tendsto (fun l : ℕ => ∏ p ∈ primes l, euler p) atTop (𝓝 C₂) := by
    apply (hm.hasProd.tendsto_prod_nat.comp ht).congr'
    filter_upwards with l
    change (∏ p ∈ range (4*l+1), euler p) = _
    symm
    apply prod_subset
    · intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp hp).1).2)
    · intro p hp hn
      unfold euler
      apply ite_eq_right
      intro hh
      exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨hh.2,Nat.le_of_lt_succ (mem_range.mp hp)⟩,hh.1⟩)
  have hq := (tendsto_const_nhds (x:=C₂)).div ht' C₂_pos.ne'
  rw [div_self C₂_pos.ne'] at hq
  apply hq.congr'
  filter_upwards with l
  have hp : 0 < ∏ p ∈ primes l, euler p := prod_pos (fun p _ => euler_pos _)
  apply (div_eq_iff hp.ne').mpr
  rw [mul_assoc,mul_comm (truncMain _)]
  exact (show C₂ = C₂ * 1 by ring).trans
    (congrArg (fun a => C₂*a) (section_main (primes_good l)).symm)

theorem tend_B : Tendsto (fun k : ℕ => B k 0) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨l,hl⟩ := (tend_trunc.eventually_const_lt ha).exists
    have hlim : Tendsto (fun k : ℕ => ((2:ℝ)^k)^2) atTop atTop := by
      exact (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
    have hw : Tendsto (fun k : ℕ => C₂ * cost (primes l) / ((2:ℝ)^k)^2)
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlim
    have hconv := (tendsto_const_nhds (x:=C₂*truncMain (primes l))).sub hw
    rw [sub_zero] at hconv
    filter_upwards [hconv.eventually_const_lt hl,
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)).eventually (eventually_ge_atTop l)]
      with k hk hle
    exact hk.trans_le (trunc_lower hle)
  · intro b hb
    exact Eventually.of_forall fun k => (B_zero_le k).trans_lt hb

theorem forced_window (hs : stable) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, |A k (-1) - C₂| ≤ C₂/4 + ε := by
  have ht := (tend_A.sub tend_B).abs
  rw [sub_self,abs_zero] at ht
  obtain ⟨a,_,ha⟩ := hs
  filter_upwards [ht.eventually_lt_const hε,eventually_ge_atTop a] with k hk hk'
  have h := (endpoint_gap k).trans (ha k hk')
  have h₁ := abs_le.mp h
  have h₂ := abs_lt.mp hk
  rw [abs_le]
  constructor <;> linarith


end
end WalshEndpoints


/-
  The antipodal Walsh integral, rewritten exactly using Hamming-shell
  averages and a Bernstein polynomial. The finite total-variation test
  below is sufficient, not necessary; no positivity is assumed for the
  signed discrepancies themselves.
-/

open Finset Filter MeasureTheory
open scoped Topology BigOperators Classical
namespace WalshEndpoints
noncomputable section

def beta (k j : ℕ) (z : ℝ) :=
  (bernsteinPolynomial ℝ k j).eval ((1+z)/2)

def betaD (k j : ℕ) (z : ℝ) :=
  (bernsteinPolynomial ℝ k j).derivative.eval ((1+z)/2) * (1/2:ℝ)

def mix (k : ℕ) (c : ℕ → ℝ) (z : ℝ) :=
  ∑ j ∈ range (k+1), beta k j z * c j

def diff (c : ℕ → ℝ) (j : ℕ) := c (j+1) - c j
def run (c : ℕ → ℝ) (j : ℕ) := ∑ i ∈ range j, |diff c i|

lemma beta_value (k j : ℕ) (z : ℝ) :
    beta k j z = (k.choose j:ℝ)*((1+z)/2)^j*((1-z)/2)^(k-j) := by
  unfold beta
  simp only [bernsteinPolynomial,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_natCast,Polynomial.eval_X,Polynomial.eval_sub,Polynomial.eval_one]
  rw [show 1-(1+z)/2=(1-z)/2 by ring]

lemma beta_nn (k j : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (-1:ℝ) 0) :
    0 ≤ beta k j z := by
  rw [beta_value]
  have h₁ : 0 ≤ 1 + z := by linarith [hz.1]
  have h₂ : 0 ≤ 1 - z := by linarith [hz.2]
  positivity

set_option maxHeartbeats 1000000 in
lemma beta_deriv (k j : ℕ) (z : ℝ) : HasDerivAt (beta k j) (betaD k j z) z := by
  have ht : HasDerivAt (fun z : ℝ => (1+z)/2) (1/2:ℝ) z := by
    simpa using ((hasDerivAt_id' z).const_add (1:ℝ)).div_const 2
  let P := bernsteinPolynomial ℝ k j
  have hw := (P.hasDerivAt ((1+z)/2)).comp z ht
  exact hw

lemma betaD_succ (k j : ℕ) (z : ℝ) :
    betaD (k+1) (j+1) z = ((k:ℝ)+1)/2 * (beta k j z - beta k (j+1) z) := by
  unfold betaD beta
  rw [bernsteinPolynomial.derivative_succ_aux]
  simp
  ring

lemma betaD_zero (k : ℕ) (z : ℝ) :
    betaD (k+1) 0 z = -(((k:ℝ)+1)/2)*beta k 0 z := by
  unfold betaD beta
  rw [bernsteinPolynomial.derivative_zero]
  simp
  ring

lemma beta_past (k : ℕ) (z : ℝ) : beta k (k+1) z = 0 := by
  rw [beta,bernsteinPolynomial.eq_zero_of_lt ℝ (by omega : k<k+1),Polynomial.eval_zero]

lemma smooth_mix (k : ℕ) (c : ℕ → ℝ) : ContDiff ℝ 1 (mix k c) := by
  unfold mix
  simp_rw [beta_value]
  fun_prop


lemma mix_deriv_raw (k : ℕ) (c : ℕ → ℝ) (z : ℝ) :
    deriv (mix k c) z = ∑ j ∈ range (k+1), betaD k j z * c j := by
  exact (HasDerivAt.fun_sum (u:=range (k+1))
    (fun j _ => (beta_deriv k j z).mul_const (c j))).deriv

lemma parts (k : ℕ) (b c : ℕ → ℝ) (hb : b (k+1)=0) :
    (∑ j ∈ range (k+1), (b j - b (j+1)) * c (j+1)) - b 0*c 0 =
      ∑ j ∈ range (k+1), b j * diff c j := by
  have ht := sum_range_succ' (fun j => b j*c j) (k+1)
  rw [sum_range_succ,hb,zero_mul,add_zero] at ht
  simp only [diff,sub_mul,mul_sub,sum_sub_distrib]
  linarith only [ht]

theorem mix_deriv (k : ℕ) (c : ℕ → ℝ) (z : ℝ) :
    deriv (mix (k+1) c) z = ((k:ℝ)+1)/2 * mix k (diff c) z := by
  rw [mix_deriv_raw,sum_range_succ']
  simp_rw [betaD_succ,betaD_zero,mul_assoc,← mul_sum]
  have h := parts k (fun j => beta k j z) c (beta_past k z)
  unfold mix
  rw [← h]
  ring

lemma mix_neg (k : ℕ) (c : ℕ → ℝ) : mix k c (-1) = c 0 := by
  unfold mix beta
  simp only [add_neg_cancel,zero_div,bernsteinPolynomial.eval_at_0]
  simp

lemma mix_zero (k : ℕ) (c : ℕ → ℝ) :
    mix k c 0 = (∑ j ∈ range (k+1), (k.choose j:ℝ)*c j)/(2:ℝ)^k := by
  unfold mix
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [beta_value,add_zero,sub_zero,mul_assoc (k.choose j:ℝ),
    ← pow_add,Nat.add_sub_of_le hj',div_pow,one_pow]
  ring

lemma derivative_domination (k : ℕ) (c : ℕ → ℝ) {z : ℝ} (hz : z ∈ Set.Icc (-1:ℝ) 0) :
    |deriv (mix (k+1) c) z| ≤ deriv (mix (k+1) (run c)) z := by
  rw [mix_deriv,mix_deriv,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((k:ℝ)+1)/2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold mix
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro j _
  have h : diff (run c) j = |diff c j| := by
    rw [diff,run,run,sum_range_succ]
    ring
  rw [abs_mul,abs_of_nonneg (beta_nn _ _ hz),h]


def grid (k : ℕ) := range (2^k) ×ˢ range (2^k)
def phaseIdx (k : ℕ) (a : ℕ × ℕ) := same k a.1 a.2
def residual (a : ℕ × ℕ) := f a.1 * f a.2 - model (2*a.1+2*a.2+2)
def shellSet (k j : ℕ) := (grid k).filter fun a => phaseIdx k a = j
def coeff (k j : ℕ) := (∑ a ∈ shellSet k j, residual a) / ((2:ℝ)^k * k.choose j)

lemma idx_range (k : ℕ) (a : ℕ × ℕ) : phaseIdx k a ∈ range (k+1) :=
  mem_range.mpr (Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_range _)))

lemma single_shell (k j : ℕ) (hj : j ∈ range (k+1)) (z : ℝ) :
    beta k j z * coeff k j =
      (∑ a ∈ shellSet k j, noise k a.1 a.2 z * residual a) / (2:ℝ)^k := by
  have hch : 0 < (k.choose j:ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [coeff,beta_value,sum_div,sum_div,mul_sum]
  apply sum_congr rfl
  intro a ha
  have he : same k a.1 a.2 = j := (mem_filter.mp ha).2
  rw [noise,he]
  field_simp

theorem expansion (k : ℕ) : A k - B k = mix k (coeff k) := by
  funext z
  have htag := sum_fiberwise_of_maps_to (s:=grid k) (t:=range (k+1)) (g:=phaseIdx k)
    (fun a _ => idx_range k a) (fun a => noise k a.1 a.2 z * residual a)
  have hmix : mix k (coeff k) z =
      (∑ a ∈ grid k, noise k a.1 a.2 z * residual a) / (2:ℝ)^k := by
    unfold mix
    rw [← htag,sum_div]
    exact sum_congr rfl fun j hj => single_shell k j hj z
  rw [hmix,Pi.sub_apply,A,B,expectation,expectation,← sub_div,grid,sum_product]
  simp only [residual,mul_sub,sum_sub_distrib]

lemma coeff_zero (k : ℕ) : coeff k 0 = A k (-1) - C₂ := by
  have h := congrFun (expansion k) (-1)
  rw [Pi.sub_apply,B_neg,mix_neg] at h
  exact h.symm

theorem exact_deriv (k : ℕ) (z : ℝ) :
    deriv (A (k+1)) z - deriv (B (k+1)) z =
      ((k:ℝ)+1)/2 * mix k (diff (coeff (k+1))) z := by
  have hA : ContDiff ℝ 1 (A (k+1)) := smooth _ _
  have hB : ContDiff ℝ 1 (B (k+1)) := smooth _ _
  rw [← deriv_sub (hA.differentiable one_ne_zero z) (hB.differentiable one_ne_zero z),
      expansion,mix_deriv]


def budget (k : ℕ) : ℝ :=
  (∑ j ∈ range (k+1), (k.choose j:ℝ)*run (coeff k) j)/(2:ℝ)^k

def tailMass (k i : ℕ) : ℝ :=
  (∑ j ∈ range (k+1), if i < j then (k.choose j:ℝ) else 0)/(2:ℝ)^k

lemma budget_as_tail (k : ℕ) :
    budget k = ∑ i ∈ range k, tailMass k i * |diff (coeff k) i| := by
  have hr (j : ℕ) (hj : j ∈ range (k+1)) :
      run (coeff k) j = ∑ i ∈ range k, if i < j then |diff (coeff k) i| else 0 := by
    have hle := Nat.le_of_lt_succ (mem_range.mp hj)
    have hset : (range k).filter (fun i => i < j) = range j := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    rw [← sum_filter,hset,run]
  unfold budget tailMass
  calc
    _ = (∑ j ∈ range (k+1), ∑ i ∈ range k,
        (if i < j then (k.choose j:ℝ) else 0) * |diff (coeff k) i|)/(2:ℝ)^k := by
      congr 1
      apply sum_congr rfl
      intro j hj
      rw [hr j hj,mul_sum]
      apply sum_congr rfl
      intro i _
      split <;> simp
    _ = _ := by
      rw [sum_comm,sum_div]
      apply sum_congr rfl
      intro i _
      rw [← sum_mul]
      ring

lemma majorant (k : ℕ) :
    variation (k+1) ≤ budget (k+1) := by
  let c := coeff (k+1)
  let p := mix (k+1) c
  let q := mix (k+1) (run c)
  have hp : ContDiff ℝ 1 p := smooth_mix _ _
  have hq : ContDiff ℝ 1 q := smooth_mix _ _
  have ht := intervalIntegral.integral_deriv_eq_sub' (a:=(-1:ℝ)) (b:=0) q rfl
    (fun z _ => hq.differentiable one_ne_zero z) (hq.continuous_deriv le_rfl).continuousOn
  have hdom : (∫ z in (-1:ℝ)..0, |deriv p z|) ≤ ∫ z in (-1:ℝ)..0, deriv q z := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((hp.continuous_deriv le_rfl).abs.intervalIntegrable _ _)
      ((hq.continuous_deriv le_rfl).intervalIntegrable _ _)
    exact fun z hz => derivative_domination k c hz
  have hder : ∀ z : ℝ, deriv (A (k+1)) z - deriv (B (k+1)) z = deriv p z := by
    intro z
    rw [exact_deriv]
    exact (mix_deriv k c z).symm
  unfold variation
  simp_rw [hder]
  refine hdom.trans_eq (ht.trans ?_)
  change mix (k+1) (run c) 0 - mix (k+1) (run c) (-1) = _
  rw [mix_zero,mix_neg]
  have hz : run c 0 = 0 := by simp [run]
  rw [hz,sub_zero]
  rfl

theorem weighted_shell_test (k : ℕ) (hk : 1 ≤ k) :
    variation k ≤ ∑ i ∈ range k, tailMass k i * |coeff k (i+1) - coeff k i| := by
  cases k with
  | zero => omega
  | succ k =>
    exact (majorant k).trans_eq (budget_as_tail (k+1))

theorem stable_of_shell_test
    (h : ∀ᶠ k : ℕ in atTop,
      (∑ i ∈ range k, tailMass k i * |coeff k (i+1) - coeff k i|) ≤ C₂ / 4) : stable := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  exact ⟨max 1 m,le_max_left _ _,fun k hk =>
    (weighted_shell_test k (le_trans (le_max_left _ _) hk)).trans (hm k (by omega))⟩


theorem variation_formula (k : ℕ) :
    variation (k+1) =
    ((k:ℝ)+1)/2 * (∫ z in (-1:ℝ)..0, |mix k (diff (coeff (k+1))) z|) := by
  unfold variation
  simp_rw [exact_deriv,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((k:ℝ)+1)/2)]
  rw [intervalIntegral.integral_const_mul]

theorem exact_shell_iff :
    stable ↔ ∀ᶠ k : ℕ in atTop,
      ((k:ℝ)+1) * (∫ z in (-1:ℝ)..0, |mix k (diff (coeff (k+1))) z|) ≤ C₂/2 := by
  constructor
  · rintro ⟨m,_,hm⟩
    filter_upwards [eventually_ge_atTop m] with k hk
    have h := hm (k+1) (by omega)
    rw [variation_formula] at h
    linarith only [h]
  · intro h
    obtain ⟨m,hm⟩ := eventually_atTop.mp h
    refine ⟨m+1,by omega,?_⟩
    rintro (_|k) hk
    · omega
    · rw [variation_formula]
      linarith only [hm k (by omega)]


end
end WalshEndpoints


/-
  Exact low-dimensional obstruction. A violation at k=5 only constrains
  the cutoff in the frozen assertion; it does not disprove eventuality.
-/

open Finset Filter MeasureTheory
open scoped Topology BigOperators Classical
namespace WalshEndpoints
noncomputable section

lemma small_B_lower {k : ℕ} (hk : 3 ≤ k) : 5*C₂/4 ≤ B k 0 := by
  have hp : primes 1 = {3} := by decide
  have hps : ({3}:Finset ℕ).powerset = {∅,{3}} := by decide
  have hmain : truncMain (primes 1) = 4/3 := by
    rw [hp]
    norm_num [truncMain,hps,wval,dval,weight]
  have hcost : cost (primes 1) = 4 := by
    rw [hp]
    norm_num [cost,hps,wval,dval,weight]
  have hh := trunc_lower (k:=k) (show 1 ≤ (2:ℕ)^k from Nat.one_le_pow _ _ (by decide))
  rw [hmain,hcost] at hh
  have ht : (8:ℝ) ≤ 2^k := by
    exact le_trans (by norm_num : (8:ℝ) ≤ 2^3) (pow_le_pow_right₀ (by norm_num) hk)
  have he : C₂ * 4 / ((2:ℝ)^k)^2 ≤ C₂/12 := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : (64:ℝ) ≤ ((2:ℝ)^k)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hsq C₂_pos.le,C₂_pos]
  linarith only [hh,he]

lemma reverse_gap {k : ℕ} (hk : 3 ≤ k) (ha : A k 0 < A k (-1)) :
    C₂/4 < variation k := by
  have h := (abs_le.mp (endpoint_gap k)).1
  linarith only [h,ha,small_B_lower hk]

lemma log_lower (p : ℝ) (hp : 0 < p) (h e : ℕ) :
    (e:ℝ) * 0.69314718 + 1 - (2:ℝ)^e / p^h ≤ (h:ℝ)*Real.log p := by
  have hlog := Real.one_sub_inv_le_log_of_pos
    (show (0:ℝ)<p^h / 2^e from by positivity)
  rw [inv_div, Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hlog
  have ht := mul_le_mul_of_nonneg_left
    (by linarith [Real.log_two_gt_d9] : (0.69314718:ℝ) ≤ Real.log 2) (Nat.cast_nonneg e)
  linarith

lemma log_upper (p : ℝ) (hp : 0 < p) (e : ℕ) :
    Real.log p ≤ (e:ℝ)*0.693147181 + p/2^e - 1 := by
  have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ)<p/2^e from by positivity)
  rw [Real.log_div hp.ne' (by positivity), Real.log_pow] at hlog
  have ht := mul_le_mul_of_nonneg_left
    (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ (0.693147181:ℝ)) (Nat.cast_nonneg e)
  linarith


set_option maxHeartbeats 1300000 in
lemma mean_five : A 5 0 ≤ 0.672 := by
  let P : ℕ := 58644190679703485491635
  have hs : ∏ p ∈ Nat.primesLE 64, p = 2 * P := by decide
  have hp : (0:ℝ) < P := by unfold P; norm_num
  have htheta : Chebyshev.theta (64:ℕ) = Real.log 2 + Real.log P := by
    rw [Chebyshev.theta_eq_sum_primesLE_log,← Real.log_prod]
    · rw [← Nat.cast_prod,hs,Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hp.ne']
    · exact fun p h => by exact_mod_cast (Nat.mem_primesLE.mp h).2.ne_zero
  have hlb : 0 ≤ Real.log P := Real.log_nonneg (by unfold P; norm_num)
  have hub : Real.log P ≤ 52.46 := by
    apply (log_upper P hp 76).trans
    unfold P
    norm_num
  have hm : 0 < (2:ℕ)^5 := by decide
  rw [A_zero,sum_f hm]
  rw [show 2*(2:ℕ)^5 = 64 by decide,htheta,add_sub_cancel_left]
  exact (pow_le_pow_left₀ (by positivity) (show Real.log P / 2 / 2^5 ≤ (52.46:ℝ)/2/2^5 by gcongr) 2).trans
    (by norm_num)


set_option maxHeartbeats 2200000 in
lemma antipodal_five : 0.673 ≤ A 5 (-1) := by
  have h3 : (10986/10000:ℝ) ≤ Real.log 3 := by
    have h := log_lower 3 (by norm_num) 12 19
    norm_num at h
    linarith only [h]
  have h5 : (16093/10000:ℝ) ≤ Real.log 5 := by
    have h := log_lower 5 (by norm_num) 3 7
    norm_num at h
    linarith only [h]
  have h11 : (23978/10000:ℝ) ≤ Real.log 11 := by
    have h := log_lower 11 (by norm_num) 11 38
    norm_num at h
    linarith only [h]
  have h17 : (28331/10000:ℝ) ≤ Real.log 17 := by
    have h := log_lower 17 (by norm_num) 11 45
    norm_num at h
    linarith only [h]
  have h23 : (31352/10000:ℝ) ≤ Real.log 23 := by
    have h := log_lower 23 (by norm_num) 2 9
    norm_num at h
    linarith only [h]
  have h61 : (41103/10000:ℝ) ≤ Real.log 61 := by
    have h := log_lower 61 (by norm_num) 12 71
    norm_num at h
    linarith only [h]
  have h59 : (40774/10000:ℝ) ≤ Real.log 59 := by
    have h := log_lower 59 (by norm_num) 9 53
    norm_num at h
    linarith only [h]
  have h53 : (39702/10000:ℝ) ≤ Real.log 53 := by
    have h := log_lower 53 (by norm_num) 11 63
    norm_num at h
    linarith only [h]
  have h47 : (38501/10000:ℝ) ≤ Real.log 47 := by
    have h := log_lower 47 (by norm_num) 9 50
    norm_num at h
    linarith only [h]
  have h41 : (37134/10000:ℝ) ≤ Real.log 41 := by
    have h := log_lower 41 (by norm_num) 11 59
    norm_num at h
    linarith only [h]
  have b3 := mul_le_mul h3 h61 (by norm_num) (Real.log_nonneg (by norm_num))
  have b5 := mul_le_mul h5 h59 (by norm_num) (Real.log_nonneg (by norm_num))
  have b11 := mul_le_mul h11 h53 (by norm_num) (Real.log_nonneg (by norm_num))
  have b17 := mul_le_mul h17 h47 (by norm_num) (Real.log_nonneg (by norm_num))
  have b23 := mul_le_mul h23 h41 (by norm_num) (Real.log_nonneg (by norm_num))
  rw [A_neg]
  norm_num [Finset.sum_range_succ,f,flip]
  linarith only [b3,b5,b11,b17,b23]


theorem violation_five : C₂/4 < variation 5 :=
  reverse_gap (by decide) (lt_of_le_of_lt mean_five (lt_of_lt_of_le (by norm_num) antipodal_five))

theorem cutoff_six {m : ℕ} (h : ∀ k : ℕ, m ≤ k → variation k ≤ C₂/4) : 6 ≤ m := by
  by_contra! hm
  exact (not_lt_of_ge (h 5 (by omega))) violation_five


end
end WalshEndpoints
#print axioms WalshEndpoints.endpoint_gap
#print axioms WalshEndpoints.A_neg
#print axioms WalshEndpoints.B_neg
#print axioms WalshEndpoints.tend_A
#print axioms WalshEndpoints.C₂_pos
#print axioms WalshEndpoints.exact_rectangle
#print axioms WalshEndpoints.B_zero_le
#print axioms WalshEndpoints.weighted_lower
#print axioms WalshEndpoints.many_representations
#print axioms WalshEndpoints.power_of_two_goldbach
#print axioms WalshEndpoints.frozen_iff
#print axioms WalshEndpoints.tend_B
#print axioms WalshEndpoints.forced_window
#print axioms WalshEndpoints.expansion
#print axioms WalshEndpoints.exact_deriv
#print axioms WalshEndpoints.budget_as_tail
#print axioms WalshEndpoints.weighted_shell_test
#print axioms WalshEndpoints.stable_of_shell_test
#print axioms WalshEndpoints.exact_shell_iff
#print axioms WalshEndpoints.violation_five
#print axioms WalshEndpoints.cutoff_six
