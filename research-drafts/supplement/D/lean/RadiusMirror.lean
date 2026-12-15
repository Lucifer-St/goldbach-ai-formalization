import R5CircleDense

/-! Four residue tests for reflections away from the midpoint.
    As in the six-test argument in R5CircleDense, discard the primes
    dividing the discriminant. The bound is uniform in the centre. -/

open Finset Filter
open scoped Classical
open PredecessorRadii (reps logarithm tend_double)
namespace RadiusMirror
noncomputable section

def mirror (N H : ℕ) := ProbeSieve.ways N (2*H)
abbrev I := Fin 4
def T (N H : ℕ) : I → ℤ := ![0,N,2*(H:ℤ),2*(H:ℤ)-N]
def sgn : I → ℤ := ![1,-1,-1,1]
def delta (N H : ℕ) (i j : I) := if i=j then 1 else (T N H i - T N H j).natAbs
def discr (N H : ℕ) := ∏ i : I, ∏ j : I, delta N H i j

theorem discr_bounds {N H : ℕ} (hn : 2 ≤ N) (hh : 0 < H) (hu : H < N)
    (hne : 2*H ≠ N) : 0 < discr N H ∧ discr N H ≤ (2*N)^100 := by
  have hi : Function.Injective (T N H) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [T] at h; omega)
  have hb (i : I) : -(N:ℤ) ≤ T N H i ∧ T N H i ≤ 2*(N:ℤ) := by
    fin_cases i <;> simp [T] <;> omega
  have hD (i j : I) : delta N H i j ≤ (2*N)^2 := by
    have := hb i
    have := hb j
    have : delta N H i j ≤ 3*N := by unfold delta; split <;> omega
    exact this.trans (by nlinarith)
  unfold discr
  constructor
  · refine prod_pos fun i _ => prod_pos fun j _ => ?_
    unfold delta
    split
    · exact Nat.one_pos
    next h => exact Int.natAbs_pos.mpr (sub_ne_zero.mpr (fun he => h (hi he)))
  · calc
      _ ≤ ∏ _i : I, ∏ _j : I, (2*N)^2 :=
        Finset.prod_le_prod (fun i _ => Finset.prod_le_prod (fun j _ => hD i j))
      _ = (2*N)^32 := by simp [I,← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

def roots (N H p : ℕ) := univ.image fun i : I => (T N H i : ZMod p).val

theorem valid (N H : ℕ) :
    ProbeSieve.Valid (ProbeSieve.ps (2*N) (discr N H)) (roots N H) 4 := by
  intro p hp
  obtain ⟨hp,_,hn⟩ := mem_filter.mp hp
  letI : Fact p.Prime := ⟨(Nat.mem_primesLE.mp hp).2⟩
  unfold roots
  constructor
  · exact image_subset_iff.mpr (fun i _ => mem_range.mpr (ZMod.val_lt _))
  · have hi : Function.Injective (fun i : I => (T N H i : ZMod p).val) := by
      intro i j he
      by_contra hij
      have heq : (T N H i : ZMod p) = (T N H j : ZMod p) := ZMod.val_injective p he
      have hd : (p:ℤ) ∣ T N H i - T N H j := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,heq,sub_self]
      have hd' : p ∣ delta N H i j := by
        simp only [delta,if_neg hij]
        simpa using Int.natAbs_dvd_natAbs.mpr hd
      have ha := Finset.dvd_prod_of_mem (delta N H i) (mem_univ j)
      have hb := Finset.dvd_prod_of_mem (fun k => ∏ j : I, delta N H k j) (mem_univ i)
      exact hn (hd'.trans (ha.trans hb))
    rw [card_image_of_injective _ hi]
    simp [I]

theorem prime_tests {N H x : ℕ} (hx : x ∈ mirror N H) :
    ∀ i : I, ∃ q : ℕ, Nat.Prime q ∧ (x:ℤ) - T N H i = sgn i * q := by
  obtain ⟨hx,hxH,hy⟩ := mem_filter.mp hx
  obtain ⟨h₁,ha,hb⟩ := mem_filter.mp hx
  obtain ⟨h₂,hc,hd⟩ := mem_filter.mp hy
  have := mem_Icc.mp h₁
  have := mem_Icc.mp h₂
  have := ha.two_le
  intro i
  fin_cases i
  · exact ⟨x,ha,by simp [T,sgn]⟩
  · exact ⟨N-x,hb,by simp [T,sgn]; omega⟩
  · exact ⟨2*H-x,hc,by simp [T,sgn]; omega⟩
  · exact ⟨N-(2*H-x),hd,by simp [T,sgn]; omega⟩

def exceptional (N H : ℕ) :=
  (univ ×ˢ Icc 1 ⌊ProbeSieve.cut (2*N)⌋₊).image fun t : I × ℕ =>
    (sgn t.1*t.2 + T N H t.1).toNat

theorem exceptional_hit {N H x p : ℕ} (hx : x ∈ mirror N H)
    (hp : p ∈ ProbeSieve.ps (2*N) (discr N H)) (hz : ProbeSieve.hit (roots N H) p x) :
    x ∈ exceptional N H := by
  obtain ⟨hpa,_,_⟩ := mem_filter.mp hp
  obtain ⟨hpb,hpr⟩ := Nat.mem_primesLE.mp hpa
  letI : Fact p.Prime := ⟨hpr⟩
  obtain ⟨i,_,hi⟩ := mem_image.mp hz
  have hz' : (x:ZMod p) = (T N H i:ZMod p) := by
    apply ZMod.val_injective p
    rw [ZMod.val_natCast]
    exact hi.symm
  obtain ⟨q,hq,he⟩ := prime_tests hx i
  have hZ : (((x:ℤ)-T N H i : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub,Int.cast_natCast,hz',sub_self]
  rw [he,Int.cast_mul,Int.cast_natCast] at hZ
  have hcf : (sgn i : ZMod p) ≠ 0 := by fin_cases i <;> simp [sgn]
  have hd : p ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hZ).resolve_left hcf)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hpr hq).mp hd
  refine mem_image.mpr ⟨(i,p),mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨hpr.pos,hpb⟩⟩,?_⟩
  change (sgn i*p + T N H i).toNat = x
  rw [← he, sub_add_cancel, Int.toNat_natCast]

theorem sift (N H : ℕ) :
    ((mirror N H).card:ℝ) ≤
      (ProbeSieve.sift (2*N) (ProbeSieve.ps (2*N) (discr N H)) (roots N H)).card +
        12 * ProbeSieve.cut (2*N) := by
  let P := ProbeSieve.ps (2*N) (discr N H)
  let R := roots N H
  let S := ProbeSieve.sift (2*N) P R
  have hsub : mirror N H ⊆ S ∪ exceptional N H := by
    intro x hx
    by_cases hn : ∀ p ∈ P, ¬ProbeSieve.hit R p x
    · have hh := mem_Icc.mp (mem_filter.mp (mem_filter.mp hx).1).1
      exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩)
    push Not at hn
    obtain ⟨p,hp,hz⟩ := hn
    exact mem_union_right _ (exceptional_hit hx hp hz)
  have hb : (exceptional N H).card ≤ 4*⌊ProbeSieve.cut (2*N)⌋₊ :=
    card_image_le.trans (by simp [I,Nat.card_Icc])
  have hh : (mirror N H).card ≤ S.card + 4*⌊ProbeSieve.cut (2*N)⌋₊ :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hb _))
  have hhr : ((mirror N H).card:ℝ) ≤ S.card + 4*(⌊ProbeSieve.cut (2*N)⌋₊:ℝ) := by
    exact_mod_cast hh
  have hp : 0 ≤ ProbeSieve.cut (2*N) := (Real.exp_pos _).le
  change ((mirror N H).card:ℝ) ≤ S.card + 12 * ProbeSieve.cut (2*N)
  linarith only [hhr,Nat.floor_le hp,hp]

theorem four_test : ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, H ≤ N → 2*H ≠ N →
    ((mirror N H).card:ℝ) * Real.log ((2*N:ℕ):ℝ)^4 ≤
      2*(N:ℝ)*Real.log ((2*N:ℕ):ℝ)^(1/4:ℝ) := by
  have hup := ProbeSieve.upper
  unfold ProbeSieve.Upper at hup
  filter_upwards [tend_double.eventually hup, eventually_ge_atTop (2:ℕ),
    logarithm.eventually (eventually_ge_atTop 1)] with N hs hn hl
  intro H hu hne
  by_cases hh : 0 < H ∧ H < N
  · obtain ⟨h1,h2⟩ := discr_bounds hn hh.1 hh.2 hne
    have hb : 2*N ≤ (2*N)^2 := by nlinarith
    have h := hs _ _ 4 _ _ hb le_rfl h1 h2 (by decide) (by decide) (valid N H) (sift N H)
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using h
  · have he : mirror N H = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,hxH,hy⟩ := mem_filter.mp hx
      have := mem_Icc.mp (mem_filter.mp hx).1
      have := mem_Icc.mp (mem_filter.mp hy).1
      omega
    rw [he,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (zero_le_one.trans hl) _)

end
end RadiusMirror

#print axioms RadiusMirror.four_test
