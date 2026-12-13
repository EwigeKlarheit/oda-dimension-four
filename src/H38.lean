import H37

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable {W U : S.Walls z} {m : ℤ} {A : W.Over U m} {h : W.pair U}

namespace Over
variable [Fintype I] (M : (A.pad h).Tip (bank S))

def flipped : (A.pad h).Tip (bank S) :=
  ⟨M.j,M.i,M.x,M.e,M.d,M.hx,M.hx₂,M.hx₁,M.join,M.tight,M.he,M.hd,M.ej,M.ei,M.dj,M.di⟩

variable (A h) in
theorem lead (f : R4 →ₗ[ℝ] ℝ) :
    ∃ N : (A.pad h).Tip (bank S), (∀ p, W.fiber U m p → f p ≤ f (embed N.x)) ∧
      ((A.pad h).site (N.x+N.d+N.e) ∧ ∀ j, 0 < (bank S j).s (N.x+N.d+N.e)) ∧
      f (embed N.d) ≤ f (embed N.e) ∧ f (embed N.e) ≤ 0 := by
  obtain ⟨N,hn,h₁,h₂⟩ := A.top h f
  have step (d : L4) (hd : (A.pad h).holds (bank S) (N.x+d)) : f (embed d) ≤ 0 := by
    have := hn _ ((A.body h).mp ((A.pad h).real_of_int _ hd))
    rw [map_add,map_add] at this;linarith
  rcases le_total (f (embed N.d)) (f (embed N.e)) with h'|h'
  · exact ⟨N,hn,⟨h₁,h₂⟩,h',step _ N.hx₂⟩
  exact ⟨flipped N,hn,by simpa only [flipped,add_right_comm N.x N.e N.d] using And.intro h₁ h₂,
    h',step _ N.hx₁⟩

def Represents (W U : S.Walls z) (f : R4 →ₗ[ℝ] ℝ) (i j : I) (a b : ℝ) :=
  ∀ v ∈ W.vert U, f v = a * S.normal i v + b * S.normal j v

theorem objective (f : R4 →ₗ[ℝ] ℝ) (v : R4) (hv : v ∈ W.vert U) :
    f v = -f (embed M.d) * S.normal M.i v + -f (embed M.e) * S.normal M.j v := by
  rw [M.eval f (by rw [A.axis h];exact hv : v ∈ (A.pad h).axis),bank_form,bank_form,
    LinearMap.neg_apply,LinearMap.neg_apply];ring

theorem form (k : I) (v : R4) (hv : v ∈ W.vert U) :
    S.normal k v = ((bank S k).n M.d:ℝ) * S.normal M.i v +
      ((bank S k).n M.e:ℝ) * S.normal M.j v := by
  have := vert_eval M k hv
  simp only [bank_form,LinearMap.neg_apply] at this
  linarith

theorem summary {σ : ℤ} (L : Walk M σ) (f : R4 →ₗ[ℝ] ℝ)
    (h₁ : f (embed M.d) ≤ f (embed M.e)) (h₂ : f (embed M.e) ≤ 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ Represents W U f L.route.i L.route.j a b := by
  have hr : Kind M 1 0 L.route.i := L.start.symm ▸ L.base.left
  have main (v : R4) (hv : v ∈ W.vert U) :
      S.normal L.route.i v = S.normal M.i v := by
    rw [form M _ v hv,hr.2.1,hr.2.2];simp
  rcases L.shape with ⟨ha,_⟩|⟨ha,_⟩
  · refine ⟨-f (embed M.d),-f (embed M.e),by linarith,by linarith,?_⟩
    intro v hv
    rw [objective M f v hv,main _ hv,form M L.route.j v hv,ha.2.1,ha.2.2]
    simp
  refine ⟨f (embed M.e)-f (embed M.d),-f (embed M.e),by linarith,by linarith,?_⟩
  intro v hv
  rw [objective M f v hv,main _ hv,form M L.route.j v hv,ha.2.1,ha.2.2,Int.cast_one]
  ring

end Over

end Oda.Concrete.Smooth.Walls

