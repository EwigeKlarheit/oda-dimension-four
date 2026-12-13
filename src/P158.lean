import P157

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Edge36
open Edge35
variable {A : Set L4} {y : L4} {e r s : L4} {β : Bool}

variable (C : End S i j h k v w y)
include C
variable (M : Rope (S.deck i t) H P Q w y)
include M

theorem unimodular (T : S.Triad i H e r s P Q) :
    let a := P (S.step v j)
    let b := Q (S.step v j)
    let u := P (S.step v h)
    let d := Q (S.step v h)
    (-1)≤a*d-b*u ∧ a*d-b*u≤1 := by
  intro a b u d
  have hi : S.sl i (w+e)=t := by rw [S.sl_add,T.re,M.base.2,sub_zero]
  have hr : S.sl i (w+r)=t := by rw [S.sl_add,T.rf,M.base.2,sub_zero]
  have f := C.project M.thick P hi M.p
  have p := C.project M.thick P hr M.p
  have q := C.project M.thick Q hr M.q
  rw [map_add,T.ue,add_sub_cancel_left] at f
  rw [map_add,T.uf,add_sub_cancel_left] at p
  rw [map_add,T.wf,add_sub_cancel_left] at q
  have dv : a*d-b*u ∣ 1 := by
    refine ⟨S.sl j (w+e)*S.sl h (w+r)-S.sl h (w+e)*S.sl j (w+r),?_⟩
    unfold a b u d
    linear_combination f + (S.sl j (w+e)*P (S.step v j)+S.sl h (w+e)*P (S.step v h))*q -
      (S.sl j (w+e)*Q (S.step v j)+S.sl h (w+e)*Q (S.step v h))*p
  have l := Int.le_of_dvd (show (0:ℤ)<1 by decide) dv
  have r := Int.le_of_dvd (show (0:ℤ)<1 by decide) (neg_dvd.mpr dv)
  omega


variable (T : S.Triad i H e r s P Q)
  {l : I} {u : L4} (hx : x∈S.deck i t) (hd : H x<H w)
  (hu : u∈S.deck i t) (hp : H y<H u)
include M T hx hd hu hp

theorem first_axis (sj : S.sl j x=1) (sh : S.sl h x=0)
    (D : Simple S i j h l t u) : Q x-Q w= -1 ∧ Q u-Q w= -1 := by
  have p := C.project M.thick P hx.2 M.p
  have q := C.project M.thick Q hx.2 M.q
  rw [sj,sh,one_mul,zero_mul,add_zero] at p q
  obtain ⟨a,b⟩ := M.down x hx hd
  obtain ⟨c,d⟩ := M.up u hu hp
  rw [M.p] at c
  rw [M.q] at d
  have nn := (S.sl_iff _).mp hu.1
  rw [q]
  exact first (unimodular C M T) (by omega) (by omega)
    (show P u-P w<0 by omega) (show Q u-Q w<0 by omega)
    (C.project M.thick P hu.2 M.p) (C.project M.thick Q hu.2 M.q) (nn j) (nn h) D.minor

theorem last_axis (sj : S.sl j u=1) (sh : S.sl h u=0)
    (D : Simple S i j h k t x) : Q x-Q w= -1 ∧ Q u-Q w= -1 := by
  have p := C.project M.thick P hu.2 M.p
  have q := C.project M.thick Q hu.2 M.q
  rw [sj,sh,one_mul,zero_mul,add_zero] at p q
  obtain ⟨a,b⟩ := M.down x hx hd
  obtain ⟨c,d⟩ := M.up u hu hp
  rw [M.p] at c
  rw [M.q] at d
  have nn := (S.sl_iff _).mp hx.1
  rw [q]
  apply And.symm
  exact last (unimodular C M T) (by omega) (by omega) (sub_pos.mpr a) (sub_neg.mpr b)
    (C.project M.thick P hx.2 M.p) (C.project M.thick Q hx.2 M.q) (nn j) (nn h) D.minor


end Edge36

end Oda.Concrete.Smooth
