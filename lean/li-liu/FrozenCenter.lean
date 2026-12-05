import FrozenWindow
import PointwiseCentering

namespace SignedDensity
open Finset ArithmeticFunction LiLiuRank.SignedBinFacts
open scoped BigOperators

private theorem two_powers_apart {p a b : Nat} (prime : p.Prime) (lt : a<b) :
    2*p^a ≤ p^b := by
  calc 2*p^a ≤ p*p^a := Nat.mul_le_mul_right _ prime.two_le
       _ = p^(a+1) := by rw [pow_succ,mul_comm]
       _ ≤ _ := Nat.pow_le_pow_right prime.pos lt

theorem unit_on_frozen_weight {N m l : Nat} (hl : 0<l) (hm : m∈Ico 1 N) (i : Fin (2*l))
    (nz : vonMangoldt m*vonMangoldt (N-m)*(bump l i ((m:ℝ)/N))^2≠0) : m.Coprime N := by
  have bound:=mem_Ico.mp hm
  have unitN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  obtain ⟨pair,bump2⟩:=mul_ne_zero_iff.mp nz
  obtain ⟨lpos,rpos⟩:=mul_ne_zero_iff.mp pair
  have bn : bump l i ((m:ℝ)/N)≠0 := by intro h;exact bump2 (by rw [h];norm_num)
  obtain ⟨slow,shigh,smid⟩:=bump_support hl i bn
  have lower := (lt_div_iff₀ unitN).mp slow
  have upper := (div_lt_iff₀ unitN).mp shigh
  obtain ⟨p,a,hp,_,e1⟩:=(isPrimePow_nat_iff m).mp (vonMangoldt_ne_zero_iff.mp lpos)
  obtain ⟨q,b,hq,_,e2⟩:=(isPrimePow_nat_iff (N-m)).mp (vonMangoldt_ne_zero_iff.mp rpos)
  have reflectedIndex : ((N-m:Nat):ℝ)=(N:ℝ)-m := Nat.cast_sub bound.2.le
  have diff : p≠q := by
    rintro rfl
    rcases lt_trichotomy a b with h|h|h
    · have z:=two_powers_apart hp h
      rw [e1,e2] at z
      have zz : 2*(m:ℝ)≤((N-m:Nat):ℝ) := by exact_mod_cast z
      linarith
    · have eq : m=N-m := e1.symm.trans (h ▸ e2)
      apply smid
      apply (div_eq_iff unitN.ne').2
      have zz : (m:ℝ)=((N-m:Nat):ℝ) := by exact_mod_cast eq
      linarith
    · have z:=two_powers_apart hp h
      rw [e2,e1] at z
      have zz : 2*((N-m:Nat):ℝ)≤(m:ℝ) := by exact_mod_cast z
      linarith
  have co := ((Nat.coprime_primes hp hq).mpr diff).pow_left a |>.pow_right b
  rw [e1,e2] at co
  have addm : m+(N-m)=N := by omega
  exact addm ▸ Nat.coprime_self_add_right.mpr co

theorem binMass_full {l : Nat} (hl : 0<l) (i : Fin (2*l)) (N : Nat) :
    binMass N l i=(∑ m∈Ioc 0 (N-1),(bump l i ((m:ℝ)/N))^2*(vonMangoldt m*vonMangoldt (N-m)))/N := by
  have setEq : Ico 1 N=Ioc 0 (N-1) := by ext m; simp only [mem_Ico,mem_Ioc];omega
  unfold binMass
  rw [Finset.sum_filter_of_ne (fun m hm h=>unit_on_frozen_weight hl hm i h),setEq]
  congr 1
  apply sum_congr rfl
  intro m _
  exact mul_comm _ _

theorem discrete_sym {N : Nat} (l : Nat) (i : Fin (2*l)) {m : Nat} (hm : m∈Ioc 0 (N-1)) :
    (bump l i (((N-m:Nat):ℝ)/N))^2=(bump l i ((m:ℝ)/N))^2 := by
  obtain ⟨bot,top⟩:=mem_Ioc.mp hm
  have mx : m≤N := by omega
  have x0 : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
  rw [Nat.cast_sub mx,sub_div,div_self x0,bump_mirror]

theorem frozen_centering (grh : GRH) :
    ∃ C : ℝ, 1≤C ∧ ∀ {X N R l : Nat}, 2≤X → N≤X → 0<N → (R:ℝ)≤Real.sqrt X → 0<l →
    ∀ i : Fin (2*l), let w:=fun m : Nat=>(bump l i ((m:ℝ)/N))^2
      |(N:ℝ)*binMass N l i - (∑ m∈Ioc 0 (N-1),w m*(remainder R m*remainder R (N-m))) -
        GoldbachDensity.truncatedSingular N R*(∑ m∈Ioc 0 (N-1),w m)| ≤
        variation w (N-1)*(2*weightMass R*(C*Real.sqrt X*(XL X)^2+weightMass R)+(weightMass R)^2) := by
  obtain ⟨C,hC,P⟩:=actual_centering grh
  refine ⟨C,hC,?_⟩
  intro X N R l hX hN npos hr hl i w
  have nz : (N:ℝ)≠0 := by exact_mod_cast npos.ne'
  rw [binMass_full hl i N, mul_comm (N:ℝ) (_ / _), div_mul_cancel₀ _ nz]
  exact P hX hN hr w (fun _ hm=>discrete_sym l i hm)

#print axioms frozen_centering
end SignedDensity
