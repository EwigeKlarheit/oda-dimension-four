import M163

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {m:L4→+ℤ} {s:ℤ} {P:Pane X n t} {Q:Pane X m s}
variable {p q u w:L4→+ℤ} {r l k a b:ℤ}

variable {F G W H:Tone}

theorem Roof.pad {k:I} (D:S.Roof v i j h k F)
    {r u:ℝ} (hx:Turns (S.deck i 0) W r F)
    (hy:Turns (S.deck i 1) W u F)
    (A:Orders (crown (S.deck i 0) F) W r G) (E:Orders (crown (S.deck i 1) F) W u (-G))
    {l:ℤ} (hl:l=0∨l=1) (hp:S.sl i x=l) (hz:Summit (S.deck i l) F y) (lt:F x<F y)
    (hd:d∈S.shelf i j l):F x≤F d:=by
  have a:=D.angle hx hy A E
  have b:=D.swap.angle hx hy A E
  rw[D.roof_eq hl hz] at lt
  have e:F x=F v+l*F (S.step v i)+S.sl j x*F (S.step v j):=by
    rw[D.pitch F x,hp,a,b];ring
  have hj:0<S.sl j x:=by
    by_contra! hn
    linarith only [lt,e,mul_nonneg_of_nonpos_of_nonpos (Int.cast_nonpos.mpr hn) D.down.le]
  have hb:S.sl j d≤S.sl j x:=by
    rcases hd with h|h <;> have :=h.2.2 <;> omega
  rw [e,(D.facets hx hy A E).2 _ _ (S.shelf_deck _ _ _ hd)]
  exact add_le_add_right (mul_le_mul_of_nonpos_right (Int.cast_le.mpr hb) D.down.le) _

def plate (S:Smooth V I) (z:L4) (i:I) (c:Bool) (F:Tone) (p:L4) :=
  {x ∈ S.RingSites z i c | F p≤F x}

omit [Fintype I] in
theorem Stack.inverse (L:Stack B P Q c) (one:S.D z i=1)
    (M:S.RingChange z i true m s (-F)):
    Turns (S.deck i 1) (asTone n) ((n z+s:ℤ):ℝ) F:=by
  have aux(x)(hx:Summit (S.RingSites z i true) (-F) x):
      Summit (S.deck i 1) F (z-x):=by
    have e:=(Tests39.summit_flip (F:=-F) one (z-x)).mpr (by rw[sub_sub_cancel];exact hx)
    rwa[neg_neg] at e
  obtain ⟨⟨x,hx,ex⟩,y,hy,ey⟩:=M
  refine ⟨⟨_,aux x hx,?_⟩,_,aux y hy,?_⟩
  · rw[asTone_at,Int.cast_lt,L.row,AddMonoidHom.neg_apply] at ex
    rw[asTone_at,Int.cast_lt,map_sub];omega
  rw[asTone_at,Int.cast_le,L.row,AddMonoidHom.neg_apply] at ey
  rw[asTone_at,Int.cast_le,map_sub];omega

end Oda.Concrete.Smooth

