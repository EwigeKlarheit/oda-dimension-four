import M63

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

omit [Fintype I] in
theorem Double.flip (D:Double X n t):Double X (-n) (-(t+1)):=by
  obtain ⟨a,ha⟩:=D.bottom
  obtain ⟨b,hb⟩:=D.top
  refine ⟨?_,⟨b,by simp[hb]⟩,a,by rw[AddMonoidHom.neg_apply];omega⟩
  intro l;rw[AddMonoidHom.neg_apply];have :=D.bound l;omega

def readRow (S:Smooth V I) (v:V) (j h k:I) (n:L4→+ℤ) (t:ℤ):L4→+ℤ where
  toFun y:= S.project v j h k n y -t*y 0
  map_zero':=by simp
  map_add' x y:=by rw[map_add,Pi.add_apply];ring

theorem Board.read (M:S.Board v i j h k) (n:L4→+ℤ) (t:ℤ) (hx:S.sl i x=0) :
    S.readRow v j h k n t (S.lift j h k x)=n x-t:=by
  change S.project v j h k n (S.lift j h k x)-t*1=_
  rw[M.project _ hx,mul_one]

theorem Board.tilt (M:S.Board v i j h k) (n:L4→+ℤ) (t:ℤ) (hd:S.row i d=0) :
    S.readRow v j h k n t (S.tilt j h k d)=n d:=by
  have hh : S.sl i v=0:=M.i0
  have e : S.sl i (v.val+d)=0:=by unfold sl;rw[map_add,hd,add_zero];exact hh
  have eq:=S.tilt_sub j h k (v.val+d) v
  rw[add_sub_cancel_left] at eq
  rw[←eq,map_sub,M.read _ _ e,M.read _ _ hh,map_add];ring

theorem Board.inject (M:S.Board v i j h k) (hd:S.row i d=0) (he:S.tilt j h k d=0) : d=0:=by
  have hz(l): S.row l d=0:=by
    rw[←M.tilt (S.row l) 0 hd,he,map_zero]
  apply S.sl_ext v;intro l _
  rw[sl,sl,hz,map_zero]

end Oda.Concrete.Smooth

