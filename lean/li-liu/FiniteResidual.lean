import FrontierModel.Fourier
import CovarianceBudget
import MovingError

/- Mixed inversion adapted from Droll, Goldbach.Fourier.addCount_inversion, archive v0.1.0; see FrontierModel/provenance.json. -/
namespace SignedDensity
open Finset FrontierModel FrontierModel.Fourier
open scoped BigOperators

theorem mixed_inversion (f g : ℕ → ℂ) (N M n : ℕ) (hNM : 2 * N < M) (hn : n < M) :
    ∑ k ∈ range M, (expSum f N ((k : ℝ) / M))*(expSum g N ((k : ℝ) / M)) * e (-((n : ℝ) * ((k : ℝ) / M))) =
      (M : ℂ) * addCount f g N n := by
  have hM : 0 < M := by omega
  have key := kernel_sum M hM (Icc 1 N) (Icc 1 N) f g
    (fun s k => e ((s : ℝ) * ((k : ℝ) / M))) (fun t k => e ((t : ℝ) * ((k : ℝ) / M)))
    (fun k => e (-((n : ℝ) * ((k : ℝ) / M)))) (fun s t => (s : ℤ) + (t : ℤ) - (n : ℤ)) (by
      intro s t k
      show e ((s : ℝ) * ((k : ℝ) / M)) * e ((t : ℝ) * ((k : ℝ) / M)) *
          e (-((n : ℝ) * ((k : ℝ) / M))) = e ((((s : ℤ) + (t : ℤ) - (n : ℤ) : ℤ) : ℝ) * k / M)
      rw [← e_add, ← e_add]
      congr 1
      push_cast
      ring)
  calc ∑ k ∈ range M, (expSum f N ((k : ℝ) / M))*(expSum g N ((k : ℝ) / M)) * e (-((n : ℝ) * ((k : ℝ) / M)))
      = ∑ k ∈ range M, (∑ s ∈ Icc 1 N, f s * e ((s : ℝ) * ((k : ℝ) / M))) *
          (∑ t ∈ Icc 1 N, g t * e ((t : ℝ) * ((k : ℝ) / M))) *
          e (-((n : ℝ) * ((k : ℝ) / M))) := by
        refine sum_congr rfl fun k _ => ?_
        rfl
    _ = ∑ s ∈ Icc 1 N, ∑ t ∈ Icc 1 N, f s * g t *
          (if (M : ℤ) ∣ (s : ℤ) + (t : ℤ) - (n : ℤ) then (M : ℂ) else 0) := key
    _ = ∑ s ∈ Icc 1 N, (if s < n ∧ n - s ≤ N then (M : ℂ) * (f s * g (n - s)) else 0) := by
        refine sum_congr rfl fun s hs => ?_
        rw [mem_Icc] at hs
        by_cases hc : s < n ∧ n - s ≤ N
        · rw [if_pos hc, sum_eq_single (n - s)]
          · have h0 : (s : ℤ) + ((n - s : ℕ) : ℤ) - (n : ℤ) = 0 := by omega
            rw [h0, if_pos (dvd_zero _)]
            ring
          · intro t ht hne
            rw [mem_Icc] at ht
            have hnd : ¬ (M : ℤ) ∣ (s : ℤ) + (t : ℤ) - (n : ℤ) := by
              intro hdvd
              have h0 : (s : ℤ) + (t : ℤ) - (n : ℤ) = 0 := by
                apply Int.eq_zero_of_abs_lt_dvd hdvd
                rw [abs_lt]
                constructor <;> omega
              omega
            rw [if_neg hnd, mul_zero]
          · intro hnot
            exact absurd (mem_Icc.mpr ⟨by omega, hc.2⟩) hnot
        · rw [if_neg hc]
          refine sum_eq_zero fun t ht => ?_
          rw [mem_Icc] at ht
          have hnd : ¬ (M : ℤ) ∣ (s : ℤ) + (t : ℤ) - (n : ℤ) := by
            intro hdvd
            have h0 : (s : ℤ) + (t : ℤ) - (n : ℤ) = 0 := by
              apply Int.eq_zero_of_abs_lt_dvd hdvd
              rw [abs_lt]
              constructor <;> omega
            omega
          rw [if_neg hnd, mul_zero]
    _ = (M : ℂ) * addCount f g N n := by
        unfold addCount
        rw [mul_sum, sum_filter]


theorem bilinear_energy (f g : Nat → ℂ) (X M : Nat) (large : 2*X<M)
    (B : ℝ) (b0 : 0≤B) (supG : ∀ a : ℝ, ‖expSum g X a‖≤B)
    (S : Finset Nat) (rows : S⊆range M) :
    ∑ n∈S,‖addCount f g X n‖^2≤B^2*∑ m∈Icc 1 X,‖f m‖^2 := by
  let F:=fun k : Nat=>expSum f X ((k:ℝ)/M)
  let G:=fun k : Nat=>expSum g X ((k:ℝ)/M)
  have mp : 0<M := by omega
  have point (k : Nat) : ‖F k*G k‖^2≤B^2*‖F k‖^2 := by
    rw [norm_mul,mul_pow,mul_comm (‖F k‖^2)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) (supG _) 2
  apply fourier_assemble M mp S rows (addCount f g X) (fun k=>F k*G k) (fun n k=>e (-((n:ℝ)*((k:ℝ)/M)))) _
  · exact fun n hn => (mixed_inversion f g X M n large (mem_range.mp (rows hn))).symm
  · exact parseval_range_neg _ M mp
  · apply (sum_le_sum (fun k _=>point k)).trans_eq
    rw [←mul_sum,show (∑ k∈range M,‖F k‖^2) = _ from parseval_expSum f X M (by omega)]
    ring

noncomputable def finiteResidual (R m : Nat) : ℂ := (remainder R m : ℝ)
noncomputable def twistResidual (R : Nat) (h : ℝ) (m : Nat) : ℂ := finiteResidual R m*e (m*h)

private theorem twist_norm (R : Nat) (h : ℝ) (m : Nat) : ‖twistResidual R h m‖=‖finiteResidual R m‖ := by
  simp [twistResidual,e,Complex.norm_exp]

/-- A different Fourier expansion may be chosen on each row, including after observing
the masses. Only the common coefficient envelope costs anything. -/
theorem finite_residual_transfer {κ : Type*} [DecidableEq Nat] (X R : Nat)
    (T Bad : Finset Nat) (rangeRows : T⊆range (2*X+1)) (sub : Bad⊆T)
    (F : Finset κ) (freq W : κ → ℝ) (c : Nat → κ → ℂ)
    (B price : ℝ) (b0 : 0≤B) (p0 : 0≤price)
    (supR : ∀ a : ℝ, ‖expSum (finiteResidual R) X a‖≤B)
    (w0 : ∀ j∈F,0≤W j) (env : ∀ n∈T,∀ j∈F,‖c n j‖≤W j)
    (badRows : ∀ n∈Bad, price≤‖∑ j∈F, c n j*addCount (twistResidual R (freq j)) (finiteResidual R) X n‖) :
    (Bad.card:ℝ)*price^2≤(∑ j∈F,W j)^2*(B^2*∑ m∈Icc 1 X, ‖finiteResidual R m‖^2) := by
  apply count_bad T Bad F W c (fun n j=>addCount (twistResidual R (freq j)) (finiteResidual R) X n)
      _ price p0 sub w0 env _ badRows
  intro j _
  simpa only [twist_norm] using bilinear_energy (twistResidual R (freq j)) (finiteResidual R) X (2*X+1)
    (by omega) B b0 supR T rangeRows

#print axioms finite_residual_transfer
end SignedDensity
