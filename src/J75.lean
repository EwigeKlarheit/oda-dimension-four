import J74

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}

open Walls
namespace Terrace
variable (N : S.Terrace i j t r)
include N

theorem interpolates (M : S.Board v i j h k) {s w : ℤ}
    (hs : S.edgeAt i j t s h (bump S i h t))
    (hw : ∃ x ∈ S.plank i j t w, S.sl h x = bump S i h t)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (he : (1-d)*w + d*s = (r:ℝ)) : S.edgeAt i j t r h (bump S i h t) := by
  by_contra hn
  obtain ⟨x,hx,y,hy,hne,h₁,h₂⟩ := hs
  obtain ⟨p,hp,h₃⟩ := hw
  have hx' := face_mix (plank_real hp) (plank_real hx) hd.le hd' he
  have hy' := face_mix (plank_real hp) (plank_real hy) hd.le hd' he
  have hc (x : L4) (hh : S.sl h x = bump S i h t) :
      (bank S h).r (embed p + d • (embed x-embed p)) = bump S i h t := by
    rw [Row.interpolate,Row.at_int,Row.at_int,bank_int,bank_int]
    unfold sl at hh h₃
    rw [hh,h₃];ring
  have heq := N.singleton M hn hx' hy' (hc x h₁) (hc y h₂)
  exact hne (embed_inj (sub_left_inj.mp (smul_right_injective _ hd.ne' (add_left_cancel heq))))

end Terrace

end Oda.Concrete.Smooth

