import H34

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable {W U : S.Walls z} {m : ℤ} {A : W.Over U m} {h : W.pair U}

namespace Over
variable [Fintype I] (M : (A.pad h).Tip (bank S))

theorem root : embed M.x ∈ hull V :=
  ((A.body h).mp ((A.pad h).real_of_int _ M.hx)).1

theorem upright : embed M.d ∈ W.vert U := A.axis h ▸ M.hd

theorem lateral : embed M.e ∈ W.vert U := A.axis h ▸ M.he

theorem slot : W.slot U M.i M.j :=
  W.slot_of_steps U h (upright M) (lateral M) M.di M.ei M.ej

theorem live_shape (k : I) (hk : (bank S k).s M.x = 0) :
    ((bank S k).n M.d = 1 ∧ (bank S k).n M.e = 0) ∨
    ((bank S k).n M.d = 0 ∧ (bank S k).n M.e = 1) ∨
    ((bank S k).n M.d = 1 ∧ (bank S k).n M.e = 1) := by
  have hd := W.step_bound U (slot M) (root M) M.tight M.join k hk M.d (upright M) M.di M.dj
  have he := W.step_bound U (W.slot_flip U (slot M)) (root M) M.join M.tight k hk
      M.e (lateral M) M.ej M.ei
  have hd' := M.hx₁.2 k
  have he' := M.hx₂.2 k
  rw [Row.add] at hd' he'
  have h' := M.asMount.point k (A.center h)
  change (bank S k).s A.x = (bank S k).s M.x + (bank S M.i).s A.x * (bank S k).n M.d
    + (bank S M.j).s A.x * (bank S k).n M.e at h'
  have hn : ¬((bank S k).n M.d = 0 ∧ (bank S k).n M.e = 0) := by
    rintro ⟨h₁,h₂⟩;rw [h₁,h₂,mul_zero,mul_zero,hk] at h'
    have := A.inside k;omega
  omega

theorem vert_eval (k : I) {v : R4} (hv : v ∈ W.vert U) :
    extend (bank S k).n v = extend (bank S M.i).n v * (bank S k).n M.d +
      extend (bank S M.j).n v * (bank S k).n M.e :=
  M.asMount.eval k (by rw [A.axis h];exact hv)

theorem slope {k : I} {d : L4} (hd : embed d ∈ W.vert U) :
    (bank S k).n d = (bank S M.i).n d * (bank S k).n M.d +
      (bank S M.j).n d * (bank S k).n M.e := by
  have := vert_eval M k hd
  simp only [extend_at] at this;exact_mod_cast this

end Over

end Oda.Concrete.Smooth.Walls

