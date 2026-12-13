import J2

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable [Nonempty V] (S)

def prices (u : R4 →ₗ[ℝ] ℝ) (z : L4) := coord embed S.step (width_at (Y (V:=V) z) u).choose u

theorem prices_at (u : R4 →ₗ[ℝ] ℝ) (z : L4) (v : V) (h : u (Y z v) = width (Y (V:=V) z) u) :
    S.prices u z = coord embed S.step v u :=
  coord_agree (S.chart z) (width_at (Y (V:=V) z) u).choose_spec.symm h.symm

theorem prices_nonneg (u : R4 →ₗ[ℝ] ℝ) (z : L4) (i : I) : 0 ≤ S.prices u z i :=
  coord_nonneg (S.chart z) (width_at (Y (V:=V) z) u).choose_spec.symm i

theorem prices_value (u : R4 →ₗ[ℝ] ℝ) (z : L4) :
    value (S.D z) (S.prices u z) = width (Y (V:=V) z) u :=
  (vertex_cost (S.chart z) _ _).symm.trans (width_at (Y (V:=V) z) u).choose_spec

theorem trace_of (u : R4 →ₗ[ℝ] ℝ) (z : L4) {s : ℤ} {l r : ℝ}
    (q : V)
    (hq : extend p (Y z q) = (s:ℝ))
    (h₀ : (u+l • extend p) (Y z q) = width (Y (V:=V) z) (u+l • extend p))
    (h₁ : (u+r • extend p) (Y z q) = width (Y (V:=V) z) (u+r • extend p)) :
    ∃ a, S.Trace z p a (S.prices (u+l • extend p) z) s ∧ ∀ i,
      S.prices (u+r • extend p) z i = S.prices (u+l • extend p) z i + (r-l)*(a i:ℝ) := by
  rw [S.prices_at _ _ q h₀,S.prices_at _ _ q h₁]
  refine ⟨S.speed q p,⟨by exact_mod_cast (S.price_speed q p z).trans hq,q,rfl,?_⟩,?_⟩
  · intro i hi
    have hn := mt (S.level_zero i q).mpr hi
    simp [coord,step,hn]
  intro i
  simp only [coord,speed,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,extend_at,Int.cast_neg]
  ring

end Oda.Concrete.Smooth

