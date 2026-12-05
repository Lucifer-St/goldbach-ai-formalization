import SignedBinBranch

namespace SignedDensity
open Finset LiLiuRank LiLiuRank.SignedTail
open scoped BigOperators InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- At an actual modulus the rank gate cannot excuse every light bin.
The difficult direction uses the lower clipping bound for any successful witness. -/
theorem uniform_mass_of_gated_tail {k : Nat} {c D sigma : ℝ}
    (hc : 0<c) (hD : 16/15≤D) (hs : 0≤sigma)
    (T : H →L[ℂ] H) (sym : IsSelfAdjoint T) (e : HilbertBasis Nat ℂ H)
    (mu : Nat → ℝ) (diag : ∀ j,T (e j)=(mu j:ℂ) • e j)
    (J : (Fin (2*k) → ℂ) →ₗ[ℂ] H) (G Q : Fin (2*k) → ℝ)
    (raw : ∀ a,(inner ℂ (J a) (T (J a))).re=∑ i,‖a i‖^2*(sigma-G i))
    (cost : ∀ a, (sigma/(4*(c*(1+D))))*‖J a‖^2≤(sigma/8)*∑ i,‖a i‖^2)
    (norms : ∀ i,Q i≤c*(3/4+17*D/64))
    (hwin : rankAtLeast mu k (sigma/(4*(c*(1+D)))) →
      ∃ (a : Fin (2*k) → ℝ) (v : H) (z : ℝ),
        (∑ i,a i^2)=1 ∧
        (inner ℂ v (T v)).re=sigma-∑ i,a i^2*G i ∧ ‖v‖^2=∑ i,a i^2*Q i ∧
        HasSum (fun j=>signed (sigma/(4*(c*(1+D)))) (mu j)*‖inner ℂ (e j) v‖^2) z ∧ z≤sigma/8) :
    ∃ i,(207/256-31/(256*(1+D)))*sigma ≤ G i := by
  have d0 : 0≤D := by linarith
  have t0 : 0≤sigma/(4*(c*(1+D))) := by positivity
  by_cases h : rankAtLeast mu k (sigma/(4*(c*(1+D))))
  · obtain ⟨a,v,z,unit,aRaw,aCost,sm,paid⟩:=hwin h
    obtain ⟨vsum,actual,lo,_⟩:=interval t0 T sym e mu diag v
    rw [actual.unique sm,aRaw,aCost] at lo
    exact bin_floor a G Q unit hc d0 hs norms lo paid
  · have low : ¬rankAtLeast mu (2*k) (sigma/(4*(c*(1+D)))) := by
      rintro ⟨ix,inj,big⟩
      let f := Fin.castLEEmb (show k≤2*k by omega)
      exact h ⟨ix ∘ f,inj.comp f.injective,fun i=>big (f i)⟩
    obtain ⟨i,hi⟩:=bin_of_rank_below_twice T sym e diag J G raw cost low
    refine ⟨i,le_trans ?_ hi⟩
    have non : (0:ℝ)≤31/(256*(1+D)) := by positivity
    nlinarith only [mul_nonneg non hs,hs]

#print axioms uniform_mass_of_gated_tail
end SignedDensity

