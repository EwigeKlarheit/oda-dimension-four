import L15

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

namespace Board
variable (M : S.Board v i j h k)
include M

theorem mixed_price (R:S.Outside z i) (hp:S.ActiveRow i p)
    (ht:∀j,j≠i→0≤S.speed v p j) :
    3≤p v + p (S.firstSite v i) - p z ∧
    (p v + p (S.firstSite v i) - p z ≤3 → ∃l,S.Flank i l ∧
      ∀x:L4,p v-p x=S.speed v p i*S.sl i x + S.sl l x) := by
  let a := S.speed v p j
  let b := S.speed v p h
  let c := S.speed v p k
  have ha : 0≤a:=ht j M.ij.symm
  have hb : 0≤b:=ht h M.ih.symm
  have hc : 0≤c:=ht k M.ik.symm
  have hn : 0<a+b+c:=by
    by_contra! hn
    obtain ⟨d,hd,hf⟩:=hp
    have he:=M.loss p (v.val+d)
    rw [map_add,S.sl_add,hd,show S.sl i v=0 from M.i0,
      show S.speed v p j=0 from (show a=0 by omega),
      show S.speed v p h=0 from (show b=0 by omega),
      show S.speed v p k=0 from (show c=0 by omega)] at he
    rw [sub_zero,mul_zero,zero_mul,zero_mul,zero_mul] at he
    omega
  have h₁ : 3*(a+b+c) ≤ p v + p (S.firstSite v i) - p z := by
    obtain ⟨U,W,T⟩:=M.walls R
    rw [M.mixed_loss p R.one]
    unfold a b c at *
    linarith only [mul_le_mul_of_nonneg_left U ha,mul_le_mul_of_nonneg_left W hb,
      mul_le_mul_of_nonneg_left T hc]
  refine ⟨by omega,fun e=>?_⟩
  rcases (show (a=1 ∧ b=0 ∧ c=0) ∨ (a=0 ∧ b=1 ∧ c=0) ∨ (a=0 ∧ b=0 ∧ c=1) by omega)
    with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
  · refine ⟨j,M.flank,fun x=>?_⟩
    dsimp only [a,b,c] at ha hb hc
    rw [M.loss,ha,hb,hc];ring
  · refine ⟨h,M.rotate.flank,fun x=>?_⟩
    dsimp only [a,b,c] at ha hb hc
    rw [M.loss,ha,hb,hc];ring
  refine ⟨k,M.rotate.rotate.flank,fun x=>?_⟩
  dsimp only [a,b,c] at ha hb hc
  rw [M.loss,ha,hb,hc];ring

end Board

end Oda.Concrete.Smooth

