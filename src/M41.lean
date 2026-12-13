import M40

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

namespace Peak
variable (H:Peak X P)
include H

theorem impossible {r:ℤ} (hy:y 0=1) (hr:0<r)
    (hw:∀l, r*num X P (X a) l≤vol X P*num X P y l)
    (hs:r*num X P (X a) i<vol X P*num X P y i)
    (ne:a≠P i):False:=by
  let D:=vol X P
  let Y : Option (Fin 4)→α:=fun o=>o.elim a P
  let f:=fun l=>D*num X P y l-r*num X P (X a) l
  let w : Option (Fin 4)→ℤ:=fun o=>o.elim (r*D) f
  have hd:0<D:=H.pos
  have ha:0<w none:=mul_pos hr hd
  have hw' (o):0≤w o:=by
    cases o with
    | none=>exact ha.le
    | some j=>exact sub_nonneg.mpr (hw j)
  have he : (∑o,w o)=D*D :=by
    rw[Fintype.sum_option]
    change r*D + ∑l,(D*num X P y l-r*num X P (X a) l)=_
    rw[Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,H.mass,H.mass,hy,H.ht]
    dsimp[D];ring
  have hx:(∑o,w o • X (Y o))=(∑o,w o) • y:=by
    rw[Fintype.sum_option,he]
    change (r*D) • X a+∑l,(D*num X P y l-r*num X P (X a) l) • X (P l)=_
    simp only [sub_smul,mul_smul,Finset.sum_sub_distrib,←Finset.smul_sum,expansion]
    dsimp[D];abel
  obtain ⟨b,hb⟩:=H.sharp Y w hw' hy hx
  exact ne ((hb none ha).trans (hb (some i) (sub_pos.mpr hs)).symm)

end Peak

end Oda.Concrete.White

