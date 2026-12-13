import J77

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Board
open Oda.Concrete.Planar
variable {i j h k l : I} {v w : V} {x y d : L4} {t r : ℤ} (M : S.Board v i j h k)
include M

theorem side_next :
    ∃ (w : V) (k' : I), S.Board w i j h k' ∧ S.row k' (S.step v k) = 1 ∧
      1 ≤ S.level k' v := by
  obtain ⟨w,n,g,hn,hw,hg,hg',he⟩ := S.climb_edge M.k0
  have h₁ := (S.level_zero _ _).mp M.k0
  have he' (l) (hl : S.level l v=0) : l≠g := by rintro rfl;omega
  exact ⟨w,g,⟨S.base_edge M.i0 h₁ M.ik.symm hw,S.base_edge M.j0 h₁ M.jk.symm hw,
    S.base_edge M.h0 h₁ M.hk.symm hw,hg',M.ij,M.ih,he' _ M.i0,M.jh,he' _ M.j0,
    he' _ M.h0⟩,he,hg.symm ▸ hn⟩

open Walls

theorem inward (N : S.Board w i j h l) (he : S.row l (S.step v k)=1)
    (hf : S.freeLine i j t r h) (hx : x ∈ S.plank i j t r)
    (ha : S.sl h x=0) (hb : S.sl k x=0) (hc : S.sl l x=0) :
    S.row l (S.step v h) < 0 := by
  obtain ⟨p,hp,hq⟩ := hf
  have ka := hq _ _ M;have kb := hq _ _ N
  have h₁ := (M.constraints t p hp.2.2).1
  have h₂ := (Label.bump_bound (S:=S) (t:=t) i h).1
  have hp' : 0 ≤ (bank S h).r p := (show (0:ℝ) ≤ Label.bump S i h t by exact_mod_cast h₂).trans h₁
  have hm := M.objective (S.normal l) (p:=p) (x:=x)
    (by rw [hp.1,hx.2.1]) (by rw [hp.2.1,hx.2.2])
  simp only [ha,hb,Int.cast_zero,sub_zero,normal,extend_at,he,Int.cast_one,mul_one] at hm
  rw [bank_real,normal] at kb
  unfold sl at hc
  by_contra! hn
  have ht : 0 ≤ (S.row l (S.step v h) : ℝ) := by exact_mod_cast hn
  have hs : (S.height l:ℝ) - S.row l x=0 := by exact_mod_cast hc
  linarith [mul_nonneg hp' ht]
end Board

end Oda.Concrete.Smooth

