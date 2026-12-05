import UniformGate
import PrimeConsequence
import UniformCovariance

namespace SignedDensity
open Filter Finset LiLiuRank LiLiuRank.SignedBinFacts LiLiuRank.SignedTail
open scoped Topology BigOperators InnerProductSpace

/-- Only a one-sided covariance in a single frozen bin is required. -/
theorem covariance_pays (grh : GRH) :
    ∀ᶠ X : Nat in atTop, ∀ N : Nat, X≤2*N → N≤X → Even N →
    ∀ i : Fin (2*count N), -(3*sigma N/32)≤binCovariance N (cutoff X) (count N) i →
      7*sigma N/8≤binMass N (count N) i := by
  have grows : Tendsto scale atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ)<1/120 by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [uniform_covariance grh,grows.eventually_ge_atTop (704:ℝ)] with X H big
  intro N xN nx he i one
  have positive := (show (0:ℝ)<704 by norm_num).trans_le big
  have s0:=zero_le_one.trans (sigma_lower N)
  have cap : 22*sigma N/scale X≤ sigma N/32 := (div_le_iff₀ positive).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right big s0])
  have lo:=(abs_le.mp ((H N xN nx he i).trans cap)).1
  linarith

/-- With the physical form and norm identity the original conditional rank gate
implies genuine, distinct primes in the open central interval at each large modulus. -/
theorem gated_tail_needs_goldbach :
    ∀ᶠ N : Nat in atTop, ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (c D : ℝ) (_ : 0<c) (_ : 16/15≤D) (T : H →L[ℂ] H) (_ : IsSelfAdjoint T)
      (e : HilbertBasis Nat ℂ H) (mu : Nat → ℝ) (_ : ∀ j,T (e j)=(mu j:ℂ) • e j)
      (J : (Fin (2*count N) → ℂ) →ₗ[ℂ] H) (Q : Fin (2*count N) → ℝ),
      let G:=binMass N (count N)
      let s:=sigma N
      let t:=s/(4*(c*(1+D)))
      (∀ a,(inner ℂ (J a) (T (J a))).re=∑ i,‖a i‖^2*(s-G i)) →
      (∀ a,t*‖J a‖^2≤(s/8)*∑ i,‖a i‖^2) →
      (∀ i,Q i≤c*(3/4+17*D/64)) →
      (rankAtLeast mu (count N) t →
        ∃ (a : Fin (2*count N) → ℝ) (v : H) (z : ℝ),
          (∑ i,a i^2)=1 ∧ (inner ℂ v (T v)).re=s-∑ i,a i^2*G i ∧ ‖v‖^2=∑ i,a i^2*Q i ∧
          HasSum (fun j=>signed t (mu j)*‖inner ℂ (e j) v‖^2) z ∧ z≤ s/8) →
      ∃ p q : Nat,p.Prime ∧ q.Prime ∧ p+q=N ∧ p≠q ∧
        3*(N:ℝ)/8<p ∧ (p:ℝ)<5*(N:ℝ)/8 ∧ 3*(N:ℝ)/8<q ∧ (q:ℝ)<5*(N:ℝ)/8 := by
  filter_upwards [good_mass_gives_distinct_central_primes] with N actual
  intro H inst1 inst2 inst3 c D hc hD T sym e mu diag J Q G s t raw price norms win
  have s0:=zero_le_one.trans (sigma_lower N)
  obtain ⟨i,h⟩:=uniform_mass_of_gated_tail hc hD s0 T sym e mu diag J G Q raw price norms win
  apply actual
  refine ⟨i,le_trans ?_ h⟩
  have d0 : 0≤D := by linarith
  have den : 0<256*(1+D) := by positivity
  have fine : (31:ℝ)/(256*(1+D))≤31/256 := (div_le_iff₀ den).mpr (by linarith)
  nlinarith only [s0,mul_le_mul_of_nonneg_right fine s0]

#print axioms covariance_pays
#print axioms gated_tail_needs_goldbach
end SignedDensity
