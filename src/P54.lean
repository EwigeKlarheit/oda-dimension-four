import P53

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Ridge38
variable {A : Set L4} {F G : Tone} {y : L4} {m n : ℤ}

variable {e r s : L4}
namespace Shore
variable (M : Pit (S.deck i t) H P Q w) (D : Turn (S.deck i t) H P Q w F)
  (L : Shore S i j h k v w F) (ht : t=0 ∨ t=1) (U : S.Triad i H e r s P Q)

include D L ht U

theorem slopes : 0 < -S.row j e ∧ 0 < S.row j r := by
  obtain ⟨a,b,f,ha,hb,eq⟩ := D.1
  have ev (x) (hx : S.row i x=0) : F x = (-(S.row j x:ℝ))*F (S.step v j) := by
    have h := L.height D ht (x:=w+x) (by rw [S.sl_add,hx,D.2.1.1.2,sub_zero])
    rw [map_add,add_sub_cancel_left,S.sl_add,L.2.1,zero_sub,Int.cast_neg] at h
    exact h
  have he := ev e U.re
  have hr := ev r U.rf
  rw [eq e,U.ue,U.we,U.ne] at he
  rw [eq r,U.uf,U.wf,U.nf] at hr
  push_cast at he hr
  constructor
  · by_contra! h
    have hp : 0≤(S.row j e:ℝ) := Int.cast_nonneg (by omega)
    linarith only [he,ha,mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hp) L.1.down.le]
  by_contra! h
  have hp : (S.row j r:ℝ)≤0 := Int.cast_nonpos.mpr h
  linarith only [hr,hb,mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hp) L.1.down.le]

omit D ht [Fintype I] in
theorem row (he : S.sl i x=S.sl i w) :
    S.sl j x = (-S.row j e)*count P w x - (S.row j r)*count Q w x -
      (S.row j s)*count H w x := by
  have h : S.row i (x-w)=0 := by unfold sl at he; rw [map_sub];omega
  have hr := congrArg (S.row j) (U.expand _ h)
  simp only [map_add,map_sub,map_zsmul] at hr
  simp only [zsmul_eq_mul,Int.cast_id] at hr
  have := L.2.1
  unfold sl at this ⊢
  unfold count
  linarith only [hr,this]

include M
theorem charge (hx : x∈S.deck i t) (hx' : H x<H w) : 1<S.sl j x := by
  obtain ⟨y,hy,hy',eq,_⟩ := D.2.2.1
  have ey : S.sl j y=0 := (L.1.flats ht (x:=y)
    ⟨hy,fun x hx=>(D.2.1.2 x hx).trans_eq eq.symm⟩).1
  have ex : S.sl j x * count H w y =
      (-S.row j e)*det H P w x y + (S.row j r)*(-det H Q w x y) := by
    have v := L.row U (hy.2.trans M.base.2.symm)
    rw [ey] at v
    rw [L.row U (hx.2.trans M.base.2.symm)]
    unfold det
    linear_combination -count H w x * v
  obtain ⟨p,q,h⟩ := M.cross _ hx hx' _ hy hy'
  obtain ⟨a,b⟩ := L.slopes D ht U
  by_contra! bad
  linarith only [h,ex,le_mul_of_one_le_left p.le (show 1≤ -S.row j e by omega),
    le_mul_of_one_le_left (neg_nonneg.mpr q.le) (show 1≤S.row j r by omega),
    mul_le_mul_of_nonneg_right bad (show 0≤count H w y from sub_nonneg.mpr hy'.le)]

end Shore

end Ridge38

end Oda.Concrete.Smooth
