import Geometry
import Mathlib.Algebra.Algebra.Rat

open scoped BigOperators
namespace OdaXII
set_option autoImplicit false

/-- Rationality of uniquely representing coefficients of a rational column
family.  A ℚ-linear projection fixing ℚ converts the real identity into a
rational one, and independence forces the coefficients to agree. -/
theorem rational_coefficients {I : Type*} [Fintype I]
    (a : I → L5) (h : L5) (w : I → ℝ)
    (hind : LinearIndependent ℝ (fun i => embed5 (a i)))
    (hw : ∑ i, w i • embed5 (a i) = embed5 h) :
    ∃ q : I → ℚ, ∀ i, (q i : ℝ) = w i := by
  let incl : ℚ →ₗ[ℚ] ℝ := Algebra.linearMap ℚ ℝ
  have hinj : Function.Injective incl := by
    intro a b h
    exact Rat.cast_injective (show (a : ℝ) = (b : ℝ) from h)
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective incl (LinearMap.ker_eq_bot.mpr hinj)
  have hrQ (q : ℚ) : r (q : ℝ) = q := DFunLike.congr_fun hr q
  have hrZ (z : ℤ) : r (z : ℝ) = (z : ℚ) := by exact_mod_cast hrQ (z : ℚ)
  have hmul (t : ℝ) (z : ℤ) : r (t * (z : ℝ)) = r t * (z : ℚ) := by
    rw [mul_comm t, ← Rat.cast_intCast]
    change r ((z : ℚ) • t) = r t * (z : ℚ)
    rw [map_smul]
    exact mul_comm _ _
  have hcoord (p : L5 → ℤ) (e : ∑ i, w i * (p (a i) : ℝ) = (p h : ℝ)) :
      ∑ i, ((r (w i) : ℚ) : ℝ) * (p (a i) : ℝ) = (p h : ℝ) := by
    have eqQ := congrArg r e
    rw [map_sum, hrZ] at eqQ
    simp_rw [hmul] at eqQ
    exact_mod_cast eqQ
  have hq : ∑ i, ((r (w i) : ℚ) : ℝ) • embed5 (a i) = embed5 h := by
    apply Prod.ext
    · have hw' := congrArg Prod.fst hw
      have h' := hcoord Prod.fst (by simpa [embed5, Prod.fst_sum] using hw')
      simpa [embed5, Prod.fst_sum] using h'
    · ext j
      have hw' := congrFun (congrArg Prod.snd hw) j
      have h' := hcoord (fun x => x.2 j) (by simpa [embed5, embed4, Prod.snd_sum, Finset.sum_apply] using hw')
      simpa [embed5, embed4, Prod.snd_sum, Finset.sum_apply] using h'
  have hsub : ∑ i, (((r (w i) : ℚ) : ℝ) - w i) • embed5 (a i) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hq, hw, sub_self]
  refine ⟨fun i => r (w i), fun i => ?_⟩
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hind _ hsub i)

/-- A family of positive rational coefficients admits a common natural
multiple making every coefficient a strictly positive natural number. -/
theorem common_positive_denominator {I : Type*} [Fintype I]
    (q : I → ℚ) (hq : ∀ i, 0 < q i) :
    ∃ (b : ℕ) (c : I → ℕ), 2 ≤ b ∧ (∀ i, 0 < c i) ∧
      (∀ i, (b : ℚ) * q i = (c i : ℚ)) := by
  classical
  let p := ∏ i, (q i).den
  let b := 2 * p
  have hp : 0 < p := Finset.prod_pos (fun i _ => (q i).den_pos)
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hd (i : I) : (q i).den ∣ b := dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)) 2
  let m (i : I) : ℤ := ((b / (q i).den : ℕ) : ℤ) * (q i).num
  have hm (i : I) : (m i : ℚ) = (b : ℚ) * q i := by
    have hab : (b / (q i).den) * (q i).den = b := Nat.div_mul_cancel (hd i)
    have hab' : ((b / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ) = (b : ℚ) := by
      exact_mod_cast hab
    simp only [m, Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num]
    calc
      ((b / (q i).den : ℕ) : ℚ) * (q i * ((q i).den : ℚ)) =
        (((b / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ)) * q i := by ring
      _ = (b : ℚ) * q i := by rw [hab']
  have hmPos (i : I) : 0 < m i := by
    have hbQ : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
    have h := mul_pos hbQ (hq i)
    rw [← hm] at h
    exact_mod_cast h
  have hp' (i : I) : 0 < (m i).toNat := by
    have he := Int.toNat_of_nonneg (hmPos i).le
    have hh : (0 : ℤ) < ((m i).toNat : ℤ) := by rw [he]; exact hmPos i
    exact_mod_cast hh
  refine ⟨b, fun i => (m i).toNat, hb, hp', fun i => ?_⟩
  have he : (((m i).toNat : ℕ) : ℤ) = m i := Int.toNat_of_nonneg (hmPos i).le
  have heQ : ((m i).toNat : ℚ) = (m i : ℚ) := by exact_mod_cast he
  exact (hm i).symm.trans heQ.symm

end OdaXII

#print axioms OdaXII.rational_coefficients
#print axioms OdaXII.common_positive_denominator
