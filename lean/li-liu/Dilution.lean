import FrontierModel.Barrier2
import FrozenWindow
import UniformConstants

namespace SignedDensity
open Finset LiLiuRank.SignedBinFacts FrontierModel
open scoped BigOperators

noncomputable def windowWeight (N l : Nat) (i : Fin (2*l)) (m : Nat) :=
  (bump l i ((m:ℝ)/N))^2

noncomputable def windowPair (f : Nat → ℝ) (N l : Nat) (i : Fin (2*l)) :=
  (∑ m∈(Ico 1 N).filter (fun m : Nat=>m.Coprime N), f m*f (N-m)*windowWeight N l i m)/N

theorem windowPair_actual (N l : Nat) (i : Fin (2*l)) :
    windowPair (fun n => ArithmeticFunction.vonMangoldt n) N l i=binMass N l i := rfl

/-- A single honest-prime-supported weight per target works for every Li–Liu bin,
all moduli/characters and additive frequencies in Droll et al.'s theorem. -/
theorem all_frozen_bins_dilutable (N : Nat) (big : 17≤N) :
    ∃ f : Nat → ℝ,
      (∀ p, f p≠0 → p.Prime ∧ p<N) ∧
      (∀ p, 0≤f p ∧ f p≤2*primeLog p) ∧
      (∀ n≤barrier2Cutoff N, f n=primeLog n) ∧
      (∀ q : Nat, 1≤q → q≤N^2 → ∀ χ : DirichletCharacter ℂ q,
        ∀ y≤N, ‖barrierDev f (charTest q χ) y‖≤barrierBound N y) ∧
      (∀ j≤N^3, ∀ y≤N, ‖barrierDev f (expTest N j) y‖≤barrierBound N y) ∧
      (∀ w : Nat → ℝ, |∑ m∈Icc 1 N,(f m-primeLog m)*w m|≤
        7*Real.log N*(|w N|+∑ m∈Ico 1 N, |w (m+1)-w m|)) ∧
      (∀ l (i : Fin (2*l)), windowPair f N l i=0) ∧
      ¬∃ i : Fin (2*count N), 7*sigma N/8≤windowPair f N (count N) i := by
  obtain ⟨f,hw,M,_,exactSmall,chars,freq,bv,_⟩:=dilution_barrier_exact N big
  have zero (l : Nat) (i : Fin (2*l)) : windowPair f N l i=0 := by
    unfold windowPair
    have each (m : Nat) (hm : m∈(Ico 1 N).filter (fun m:Nat=>m.Coprime N)) :
        f m*f (N-m)*windowWeight N l i m=0 := by
      have h:= (mem_Ico.mp (mem_filter.mp hm).1).2
      rw [hw.2.2 m (N-m) (by omega),zero_mul]
    rw [Finset.sum_eq_zero each,zero_div]
  refine ⟨f,hw.1,fun p=>⟨(hw.2.1 p).1,M p⟩,exactSmall,chars,freq,bv,zero,?_⟩
  rintro ⟨i,hi⟩
  rw [zero] at hi
  linarith [sigma_lower N]

#print axioms all_frozen_bins_dilutable
end SignedDensity
