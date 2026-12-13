import K135

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Board
variable (M : S.Board v i j h k)
include M

theorem capped_pair (hn:¬ S.climb i (fun e=>e=h ∨ e=k))
    (hx:Site V 1 x) (hi:S.sl i x=1) (hj:0<S.sl j x) (hh:S.sl h x=0)
    (hk:S.sl k x=0) :
    ∃ (u:V) (l:I) (a b:ℤ), S.Board u l j h k ∧
       ∀d:L4,S.sl l d=1-S.sl i d+a*S.sl h d+b*S.sl k d := by
  obtain ⟨u,n,l,hn₁,N,hu,hv,hs,_⟩ := M.switch.next_j
  have up (d:L4) (hd:Site V 1 d) (dh:S.sl h d=0) (dk:S.sl k d=0) : S.sl i d≤1 := by
    by_contra! h'
    exact hn ⟨d,hd,by omega,by rintro e (rfl|rfl) <;> assumption⟩
  have nh : n=1 := by
    have H:=up u.val (one_site.mpr (vertex u)) N.h0 N.k0
    change S.level i u≤1 at H;omega
  let e:=S.speed v (S.row l) j
  let a:=S.speed v (S.row l) h
  let b:=S.speed v (S.row l) k
  have U (d:L4) : S.sl l d=1-S.sl i d+e*S.sl j d+a*S.sl h d+b*S.sl k d := by
    rw [M.row_sl,hv,nh,hs];unfold e a b;ring
  have he : e=0 := by
    obtain ⟨y,hy,yj,yl,yh,yk⟩:=N.unit
    have H:=U y;rw [yl,yj,yh,yk,mul_one,mul_zero,mul_zero] at H
    have := up y hy yh yk
    have h₁:=(S.sl_iff _).mp hx l
    rw [U,hi,hh,hk,mul_zero,mul_zero] at h₁
    have := nonneg_of_mul_nonneg_left (show 0≤e*S.sl j x by omega) hj
    omega
  exact ⟨u,l,a,b,N.switch,fun d=>by rw [U,he];ring⟩

end Board

end Oda.Concrete.Smooth

