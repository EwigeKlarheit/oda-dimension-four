import K150

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Shelf
variable {H:ℤ} (R:S.Shelf v y₁ w i j h k g l H n a b c d')
include R
theorem in_band {f:I} {e q:ℤ} (W:S.Lid k h f e) (hq:0<q) (hq':q≤1+e)
    (hT:1≤c+d'*q) (hT':q=1+e→1<c+d'*q) (ht:q=1+e→2≤H+b) : S.Pos i j h k 1 2 1 q := by
  obtain ⟨x,hi,hj,hh,hk⟩:=R.top.base.site 1 2 1 q
  obtain ⟨hp,hp'⟩:=R.left
  obtain ⟨ha,hb,hc⟩:=R.right W
  have H₁:=pitch hp hp' ha hb (fun hn he=>hc hn (ht he)) hq hq' hT hT'
  have hu : 0≤S.sl l x := by rw [R.side,hi,hj,hh,hk];linarith
  have hg : 0≤S.sl g x := by rw [R.top.plane,hj,hh,hk,mul_one];omega
  have hf : 0≤S.sl f x := by rw [W.plane,hh,hk,mul_one];omega
  refine ⟨x,W.low hh (by omega) hf ?_,hi,hj,hh,hk⟩
  intro t ht'
  rcases R.rim ht'.swap with rfl|rfl|rfl|rfl <;> omega

theorem rising (hz:S.Near z i j) (J:S.Jam z i j h k H b c d') :
    S.climb k (fun r=>r=h) := by
  by_contra! hn
  obtain ⟨x,hx,hi,hj,hh,hk⟩:=J.focus
  obtain ⟨y,f,e,_,W⟩:=R.top.base.swap.roll.cap hn hx hk hh (by omega) hx hk hh (by omega)
  have he := W.positive hz.high
  rcases J.either with ⟨hb,_,ha⟩|⟨hc,_⟩
  · have hg : 1≤c+d'*e := by
      by_contra! hp
      have h₁ := W.cost hz.high
      have h₂ := R.top.depth hz
      have h₃ := J.steep
      have h₄ := hz.high h
      linarith [mul_le_mul_of_nonneg_left h₁ (show 0≤d' by omega),
        mul_nonpos_of_nonpos_of_nonneg (show c+d'*e≤0 by omega) (show 0≤S.D z h by omega)]
    have hd := J.steep
    exact ha e ⟨R.in_band W he (by omega) hg (by omega) (by omega),
      R.in_band W (by omega) (by omega) (by linarith) (by intro;linarith) (by omega)⟩
  have hd:=J.steep
  exact J.one (by omega) (R.in_band W (by decide) (by omega) (by rw [mul_one];omega)
    (by omega) (by omega))
end Shelf

end Oda.Concrete.Smooth

