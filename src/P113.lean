import P112

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Edge35
variable {A : Set L4} {y : L4} {e r s : L4} {β : Bool}

namespace End
variable (C : End S i j h k v w y)
include C

variable (ht : t=0 ∨ t=1) (hw : S.sl i w=t) (hy : y∈S.deck i t)
  (hpos : H y=H w+1) (hx : x∈S.deck i t) (hd : H x<H w)
include ht hw hy hpos hx hd

theorem choose_aux (lr : H (S.step v j)≤H (S.step v h)) :
    ∃u∈S.deck i t,H u<H w ∧ Simple S i j h k t u := by
  have nn := (S.sl_iff _).mp hx.1
  have ek : H (S.step v k)=1 := by rw [C.along H (hy.2.trans hw.symm),hpos];ring
  have ex := C.eval H (hx.2.trans hw.symm)
  rw [ek,mul_one] at ex
  have nj : H (S.step v j)<0 := by
    by_contra! ge
    linarith only [hd,ex,nn k,mul_nonneg (nn j) ge,mul_nonneg (nn h) (ge.trans lr)]
  by_cases e : S.Pos i j h k t 1 0 0
  · obtain ⟨u,hu,hi,hj,hh,hk⟩ := e
    have l := C.eval H (hi.trans hw.symm)
    rw [hj,hh,hk,one_mul,zero_mul,zero_mul] at l
    exact ⟨u,⟨hu,hi⟩,by omega,.inl (.inl ⟨hj,hh⟩)⟩
  have he := ht.resolve_left (fun h=>e (h.symm ▸ C.board.switch.unit.switch))
  subst he
  obtain ⟨g,c,d,u,u',T⟩ := C.board.triangle_of_missing e

  have nd : 0≤d := by
    have t := T.bound (t:=1) (s:=0) (a:=0) (b:=1)
      ⟨y,hy.1,hy.2,C.one⟩
    linarith only [t]
  have no : ¬Wide S i j h k 0 := by
    rintro ⟨n,hn,u,hu,hi,hj,hh,hk⟩
    have g := T.bound (t:=n) (s:=0) (a:=0) (b:=0) ⟨u,hu,hi,hj,hh,hk⟩
    linarith only [g,hn]
  have tall (p : 0<d) : Wide S i j h k 1 := by
    obtain ⟨u,hu,hi,hh,hk,hj⟩ := T.swap.elbow
    exact ⟨_,by omega,u,hu,hi,hj,hh,hk⟩
  rcases lt_or_ge (d*H (S.step v j)+1) 0 with neg|ge
  · have dp : 0<d := by by_contra! l;rw [show d=0 by omega,zero_mul] at neg;omega
    obtain ⟨u,hu,hi,hj,hk,hh⟩ := T.swap.one_cost (t:=1) (s:=d) (by decide) nd le_rfl
    have p := C.eval H (hi.trans hw.symm)
    rw [hj,hh,hk,one_mul,zero_mul,ek] at p
    exact ⟨u,⟨hu,hi⟩,by omega,.inr ⟨rfl,.inl ⟨by omega,.inl hh,no,.inl (tall dp)⟩⟩⟩
  have neg : c*H (S.step v j)+H (S.step v h)<0 := by
    by_contra! g
    have t := T.bound (t:=1) (s:=S.sl j x) (a:=S.sl h x) (b:=S.sl k x)
      ⟨x,hx.1,hx.2,rfl,rfl,rfl⟩
    linarith only [hd,ex,mul_nonpos_of_nonneg_of_nonpos t nj.le,
      mul_nonneg (nn h) g,mul_nonneg (nn k) ge]
  have nc : 0≤c := by
    by_contra! l
    linarith only [neg,lr,mul_le_mul_of_nonpos_right (show c≤ -1 by omega) nj.le]
  obtain ⟨u,hu,hi,hj,hh,hk⟩ := T.one_cost (t:=1) (s:=c) (by decide) nc le_rfl
  have p := C.eval H (hi.trans hw.symm)
  rw [hj,hh,hk,one_mul,zero_mul] at p
  refine ⟨u,⟨hu,hi⟩,by omega,?_⟩
  rcases nc.eq_or_lt with eq|lt
  · exact .inl (.inr ⟨by omega,hh⟩)
  refine .inr ⟨rfl,.inl ⟨by omega,.inr hh,no,?_⟩⟩
  rcases nd.eq_or_lt with e|p
  · refine .inr ⟨hh,?_,?_⟩
    · intro y hy
      have g := T.bound (t:=1) (s:=S.sl j y) (a:=S.sl h y) (b:=S.sl k y)
        ⟨y,hy.1,hy.2,rfl,rfl,rfl⟩
      rw [hj]
      rw [←e,zero_mul] at g
      linarith only [g]
    obtain ⟨z,hz,zi,zj,zh,_⟩ := T.one_cost (t:=1) (s:=0) (by decide) le_rfl (by omega)
    exact ⟨z,⟨hz,zi⟩,zj,zh⟩
  exact .inl (tall p)

theorem choose :
    ∃u∈S.deck i t,H u<H w ∧ Simple S i j h k t u := by
  rcases le_total (H (S.step v j)) (H (S.step v h)) with l|l
  · exact C.choose_aux ht hw hy hpos hx hd l
  obtain ⟨u,hu,hv,hg⟩ := C.swap.choose_aux ht hw hy hpos hx hd l
  exact ⟨_,hu,hv,hg.swap⟩

end End
end Edge35

end Oda.Concrete.Smooth
