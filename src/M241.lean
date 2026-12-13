import M240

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

theorem drift_row {d:L4} (F:L4→+ℤ) (e:n x<n y):
    drift n x y (asTone (twirl n d F))=  (F d:ℝ)-drift n x y (asTone F):=by
  have h:((n y:ℝ)-n x)≠0:=(sub_pos.mpr (Int.cast_lt.mpr e)).ne'
  simp only [drift_eq,asTone_at,twirl_at,Int.cast_neg,Int.cast_add,Int.cast_mul]
  field_simp;ring

omit [Fintype I] in
theorem Road.reverse_dial (L:S.Road i B P Q ξ p q u w a b c d)
    {δ:Bool} (H:S.March z i δ n t F x y):
    dial P.reversal x y (twirl n (X Q.d-X P.d) q) 0=1-dial P x y q 0:=by
  have f:=congrArg (fun z:ℤ=>(z:ℝ)) (L.reverse_y x)
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_one] at f
  rw[dial_at,dial_at,drift_row _ (H.e.trans_lt H.f),L.tilt,Int.cast_sub,Int.cast_add,Int.cast_one]
  linarith only [f]

omit [Fintype I] in
theorem March.reverse_drift (H:S.March z i ξ n t F x y) (hr:m= -n) (d:L4) (p:L4→+ℤ):
    drift n x y (asTone (twirl m d p))= -(p d:ℝ)-drift n x y (asTone p):=by
  have h:((n y:ℝ)-n x)≠0:=H.wid.ne'
  simp only[drift_eq,asTone_at,twirl_at,hr,AddMonoidHom.neg_apply]
  push_cast;field_simp;ring

end Oda.Concrete.Smooth

