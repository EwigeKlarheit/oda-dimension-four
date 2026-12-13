import M276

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

variable {c d:ℤ}

variable {ξ:Bool}
variable {F G:Tone} {x₀ x₁ y₀ y₁:L4} {r s' k' ρ:ℝ}

variable {k g:I} {v₁ v₂:V}
theorem Triangle.primitive_block (Y:S.Triangle v v₁ v₂ i k g h j 1 0 c)
    (H:Rise (S.plank i j 0 0) (asTone n) r) (K:Rise (S.plank i j 1 0) (asTone n) s')
    (O:Orders (S.plank i j 0 0) (asTone n) r (asTone q))
    (E:Orders (S.plank i j 1 0) (asTone n) s' (-asTone q))
    (hi:S.row i x=0) (hj:S.row j x=0) (he:n x=0) (hu:q x=1):False:=by
  have h₁:0<n (S.step v k)*q (S.step v k):=by
    have e:=(Y.toggled_floor H K O E).scale O Y.near_pair.1 Y.near_pair.2
      (n:=1) (f:=S.step v k) (by simp)
    rw[asTone_at,asTone_at] at e
    exact_mod_cast e
  have h₂:n (S.step v h)*q (S.step v h)<0:=by
    have e:=Y.axis K E
    rw[asTone_at,asTone_at] at e
    exact_mod_cast e
  have p:=Y.base.formula (v.val+x)
  rw[S.sl_add i,S.sl_add j,hi,hj,show S.sl i v=0 from Y.frame.i0,
    show S.sl j v=0 from Y.frame.j0,sub_zero,zero_smul,zero_smul,add_zero,add_zero] at p
  have e:=congrArg n p
  have f:=congrArg q p
  simp only[map_add,map_zsmul,he,hu] at e f
  simp only[zsmul_eq_mul,Int.cast_id] at e f
  exact not_unit_jump (a:=S.sl k (v.val+x)) (b:=S.sl h (v.val+x)) h₁ h₂
    (by linarith only [e]) (by linarith only [f])

theorem roof_unit_block (hf:S.Loud i F)
    (H:Turns (S.deck i 0) (asTone n) r F) (K:Turns (S.deck i 1) (asTone n) s' F)
    (O:Orders (crown (S.deck i 0) F) (asTone n) r (asTone q))
    (E:Orders (crown (S.deck i 1) F) (asTone n) s' (-asTone q))
    (hi:S.row i x=0) (hf':F x=0) (he:n x=0) (hu:q x=1):False:=by
  obtain ⟨v,j,h,k,D⟩:=loud_roof hf
  have hj:=D.flat_row H K O E hi hf'
  have e:=(D.facets H K O E).1
  have H':=D.facet (.inl rfl) H
  have K':=D.facet (.inr rfl) K
  rw[e 0 (.inl rfl)] at O;rw[e 1 (.inr rfl)] at E
  obtain ⟨_,_,_,_,_,_,_,_,_,_,Y⟩:=D.flank.fold H' K' O E
  exact Y.primitive_block H' K' O E hi hj he hu

end Oda.Concrete.Smooth

