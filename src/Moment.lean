import Maximin
import Approx

/-! The simultaneous average gives an actual nondegenerate dual metric.
Use growth on odd approximants instead of perturbing a singular optimum. -/
noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity

variable {W X : Type*} [Fintype W] [AddCommGroup X] [Module ℝ X]

namespace Average
variable (L : Average W) (v : W → X) (b : ℝ)

open Classical in
def weight (i : W) := L.eval (Pi.single i 1)

theorem expand (f : W → ℝ) : L.eval f = ∑ i, L.weight i * f i := by
  classical
  have he : f = ∑ i, f i • (Pi.single i (1:ℝ) : W → ℝ) := by
    ext w
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [he]
  simp only [map_sum,map_smul,smul_eq_mul,weight,mul_comm]

def moment : (X →ₗ[ℝ] ℝ) →ₗ[ℝ] X where
  toFun f := ∑ i, (b * L.weight i * f (v i)) • v i
  map_add' f g := by simp only [LinearMap.add_apply,mul_add,add_smul,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ring

theorem moment_eval (f g : X →ₗ[ℝ] ℝ) :
    g (L.moment v b f) = b * L.eval (fun i => f (v i) * g (v i)) := by
  change g (∑ i, (b * L.weight i * f (v i)) • v i) = _
  rw [L.expand,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul]
  ring

theorem moment_symm (f g : X →ₗ[ℝ] ℝ) : g (L.moment v b f) = f (L.moment v b g) := by
  rw [L.moment_eval,L.moment_eval]
  simp only [mul_comm]

theorem moment_sq (f : X →ₗ[ℝ] ℝ) :
    f (L.moment v b f) = b * L.eval (fun i => (f (v i))^2) := by
  rw [L.moment_eval]; simp only [sq]

omit [Fintype W] in
theorem variance_bound {K t : ℝ} {g f : X →ₗ[ℝ] ℝ}
    (hn : L.eval (fun i => (g (v i))^2) = 0)
    (hb : ∀ i, |f (v i) - t*g (v i)| ≤ K) :
    L.eval (fun i => (f (v i))^2) ≤ 2*K^2 := by
  let d := fun i => (g (v i))^2
  have he : L.eval ((fun _ => 2*K^2) + (2*t^2) • d) = 2*K^2 := by
    rw [map_add,L.const_eval,map_smul,show L.eval d = 0 from hn,smul_zero,add_zero]
  rw [← he]
  apply L.mono
  intro i
  change (f (v i))^2 ≤ 2*K^2 + 2*t^2*(g (v i))^2
  have hsq := mul_self_le_mul_self (abs_nonneg _) (hb i)
  rw [← sq,sq_abs,← sq] at hsq
  nlinarith [sq_nonneg (f (v i) - 2*t*g (v i))]

end Average

namespace Selling.Realization
variable {M : Type*} [AddCommGroup M] {G : Metric M} {A : Realization G X}
  {z : M} {support : (X →ₗ[ℝ] ℝ) → ℝ} {b : ℝ} {v : W → X}

theorem nonsingular [Nonempty W] (L : Average W) (B : Coordinates M) (hb : 0 < b)
    (hz : ¬∃ m : M, z = (2:ℤ) • m)
    (hspan : ∀ g : X →ₗ[ℝ] ℝ, g ≠ 0 → ∃ i, g (v i) ≠ 0)
    (hs : ∀ f, A.oddOn z f → ∀ i, f (v i) ≤ support f)
    (hL : ∀ f, A.oddOn z f → support f ≤ b * L.eval (fun i => (f (v i))^2)) :
    ∀ g : X →ₗ[ℝ] ℝ, g ≠ 0 → 0 < g (L.moment v b g) := by
  intro g hg
  rw [L.moment_sq]
  apply mul_pos hb
  by_contra! hn
  have hn' := le_antisymm hn (L.pos _ (fun i => sq_nonneg _))
  obtain ⟨i,hi⟩ := hspan g hg
  obtain ⟨p,hp⟩ := B.odd_row z hz
  let d := fun j => |A.ext p (v j)|+2*A.price B (v j)
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image d Finset.univ_nonempty
  let K := d j
  let t := (b*(2*K^2) + K + 1) / (2*g (v i))
  have ht : 2*t*g (v i) = b*(2*K^2) + K + 1 := by
    rw [mul_comm 2 t,mul_assoc,show t = _ from rfl,div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hi)]
  let f := A.ext (A.oddApprox B p g t)
  have hf : A.oddOn z f := A.odd_approx B hp g t
  have he : ∀ u, |f (v u) - 2*t*g (v u)| ≤ K :=
    fun u => (A.odd_bound B p g (v u) t).trans (hj u (Finset.mem_univ _))
  have hm := (hs f hf i).trans ((hL f hf).trans
    (mul_le_mul_of_nonneg_left (L.variance_bound v hn' he) hb.le))
  linarith [(abs_le.mp (he i)).1]

end Selling.Realization
end Oda.Parity
