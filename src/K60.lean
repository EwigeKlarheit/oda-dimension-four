import K59

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Tight
variable (A : S.Tight z i j h m x)
include A

theorem min_pos : 0≤m := by
  obtain ⟨y,hy,_,_,_,hh,_⟩ := A.check.edge
  exact hh ▸ (S.sl_iff y).mp hy.1 h

theorem lower (P : S.Pos i j h k 1 2 a b) : S.sl h x≤a := by
  obtain ⟨y,hy,hi,hj,hh,_⟩ := P
  exact (A.low y ⟨hy,hi,hj⟩).trans_eq hh

theorem fixed (P : S.Pos i j h k 1 2 a b) (he : a≤S.sl h x) :
    S.sl h x=a ∧ S.sl k x=b := by
  obtain ⟨y,hy,hi,hj,hh,hk⟩ := P
  have h := A.single ⟨hy,hi,hj⟩ (hh.trans_le he)
  rw [h] at hh hk
  exact ⟨hh,hk⟩

theorem excl (P : S.Pos i j h k 1 2 a b) (Q : S.Pos i j h k 1 2 a c)
    (hd : a ≤ S.D z h-m) (hne : b≠c) : False := by
  obtain ⟨u,hu,hi,hj,hh,hk⟩ := P
  obtain ⟨y,hy,hi',hj',hh',hk'⟩ := Q
  exact A.deny ⟨_,hd,u,⟨hu,hi,hj⟩,y,⟨hy,hi',hj'⟩,by intro h;subst y;omega,hh,hh'⟩

theorem step (P : S.Pos i j h k 1 2 a b) (he : a=S.sl h x+1)
    (hl : ∀ p q, S.Pos i j h k 1 2 p q → S.sl h x≤p → (p-S.sl h x)*(b-S.sl k x)≤q-S.sl k x) :
    S.Stroll i j h k x := by
  obtain ⟨y,hy,hi,hj,hh,hk⟩ := P
  exact ⟨y,⟨hy,hi,hj⟩,hh.trans he,fun _ hu=> by rw [hk];exact hl _ _ (pos_of_plank _ _ hu) (A.low _ hu)⟩

theorem low_y (P : S.Pos i j h k 2 1 a b) : m≤a := by
  obtain ⟨y,hy,hi,hj,hh,_⟩ := P
  exact (A.check.min _ ⟨hy,hi,hj⟩).trans_eq hh

end Tight

end Oda.Concrete.Smooth

