import K3

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

namespace Board
variable (M : S.Board v i j h k)
include M

theorem incoming {m : ℤ} (ha : S.Pos i j h k 1 m 0 0)
    (hb : ¬S.Pos i j h k 1 (m+1) 0 0) :
    ∃ (w : V) (g : I) (n c d : ℤ), 1 ≤ n ∧ S.Board w i g h k ∧ S.level j w=n ∧
      S.level g v=n ∧ S.speed v (S.row g) i=m-n ∧
      ∀ x, S.sl g x=n+(m-n)*S.sl i x-S.sl j x+c*S.sl h x+d*S.sl k x := by
  obtain ⟨w,n,g,hn,N,hj,hg,hs,_⟩ := M.next_j
  let l := S.speed v (S.row g) i
  have hf (x) (hi : S.sl i x=1) (hh : S.sl h x=0) (hk : S.sl k x=0) :
      S.sl g x=n+l-S.sl j x := by
    rw [M.row_sl,hg,hs,hi,hh,hk];unfold l;ring
  have hl : l=m-n := by
    obtain ⟨x,hx,hi,hj,hh,hk⟩ := N.unit
    have e := hf _ hi hh hk
    have hu : S.sl j x ≤ m := by
      by_contra! h
      exact hb (M.along_j ha ⟨_,hx,hi,rfl,hh,hk⟩ (by omega) (by omega))
    obtain ⟨y,hy,hy₁,hy₂,hy₃,hy₄⟩ := ha
    have := (S.sl_iff _).mp hy g
    rw [hf _ hy₁ hy₃ hy₄] at this
    omega
  refine ⟨w,g,n,S.speed v (S.row g) h,S.speed v (S.row g) k,hn,N,hj,hg,hl,fun x => ?_⟩
  rw [M.row_sl,hg,hs,show S.speed v (S.row g) i=m-n from hl];ring

theorem on_sum {n : ℤ} (ht : 0 ≤ t) (hs : 0 ≤ s) (he : n=t+s)
    (ha : S.Pos i j h k n 0 a b) (hb : S.Pos i j h k 0 n a b) :
    S.Pos i j h k t s a b := by
  subst n
  by_cases hn : t+s=0
  · have e : t=0 := by omega
    have f : s=0 := by omega
    subst t s;exact ha
  apply M.mix (n:=t+s) (m:=s) ha hb (by omega) hs (by omega) <;> ring

end Board

end Oda.Concrete.Smooth

