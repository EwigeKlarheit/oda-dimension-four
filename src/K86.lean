import K85

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Quad
variable {v₁ v₂ v₃:V} {L H : ℤ} (Q:S.Quad v v₁ v₂ v₃ i j h k g l L H m)
include Q

theorem brim {r₁:I} (he : S.brim h k r₁) : r₁=i ∨ r₁=j ∨ r₁=g ∨ r₁=l := by
  by_contra! hn
  obtain ⟨hh,hk,u,hu,hu',hr⟩ := he
  have x₁ : S.sl i v₁.val=L := by
    have e := Q.width _ Q.east.h0 Q.east.k0
    exact by have : S.sl l v₁.val=0 := Q.east.i0;omega
  have x₃ : S.sl i v₃.val=L := by
    have e := Q.width _ Q.top.h0 Q.top.k0
    exact by have : S.sl l v₃.val=0 := Q.top.i0;omega
  have y₂ : S.sl j v₂.val=H := by
    have e := Q.height _ Q.north.h0 Q.north.k0
    rw [show S.sl i v₂.val=0 from Q.north.i0,mul_zero] at e
    have : S.sl g v₂.val=0 := Q.north.j0;omega
  have y₃ : S.sl j v₃.val=H+m*L := by
    have e := Q.height _ Q.top.h0 Q.top.k0
    rw [x₃] at e
    have : S.sl g v₃.val=0 := Q.top.j0;omega
  have hb : ∀ x:L4, S.sl h x=0 → S.sl k x=0 →
      S.sl r₁ x=S.level r₁ v+S.speed v (S.row r₁) i*S.sl i x+
        S.speed v (S.row r₁) j*S.sl j x := by
    intro x ht ht';rw [Q.base.row_sl r₁ x,ht,ht',mul_zero,mul_zero,add_zero,add_zero]
  have h₁ := Q.east.nonside hn.2.2.2 hn.2.1 hh hk
  have h₂ := Q.north.nonside hn.1 hn.2.2.1 hh hk
  have h₃ := Q.top.nonside hn.2.2.2 hn.2.2.1 hh hk
  rw [hb _ Q.east.h0 Q.east.k0,show S.sl j v₁.val=0 from Q.east.j0,x₁,mul_zero,add_zero] at h₁
  rw [hb _ Q.north.h0 Q.north.k0,show S.sl i v₂.val=0 from Q.north.i0,y₂,mul_zero,add_zero] at h₂
  rw [hb _ Q.top.h0 Q.top.k0,x₃,y₃] at h₃
  have hx := Q.width _ hu hu'
  have hy := Q.height _ hu hu'
  have hl : 0≤S.sl l u.val := S.level_nonneg _ _
  have hg : 0≤S.sl g u.val := S.level_nonneg _ _
  have HP : 0<S.sl r₁ u.val := by
    rw [hb _ hu hu']
    exact quad_positive (S.level_nonneg _ _) (by omega) (S.level_nonneg _ _) (by omega)
      (Q.base.nonside hn.1 hn.2.1 hh hk) h₁ h₂ h₃
  exact HP.ne' hr
end Quad

end Oda.Concrete.Smooth

