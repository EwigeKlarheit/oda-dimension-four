import M196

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

def Glint (p q n:L4→+ℤ) (F:Tone):=∃e f l:ℝ,0<e ∧ 0<f ∧ ∀x,F x=e*p x-f*q x+l*n x

theorem Glint.flip (J:Glint p q n F) (hm:m= -n):Glint q p m (-F):=by
  obtain ⟨e,f,l,h,k,H⟩:=J
  refine ⟨f,e,l,k,h,fun x=>?_⟩
  rw[AddMonoidHom.neg_apply,H,hm,AddMonoidHom.neg_apply,Int.cast_neg];ring

theorem Glint.interpolate (J:Glint p q n F) (hn:n x<n y) :
    ∃e f l:ℝ,(∀x,F x=e*p x-f*q x+l*n x) ∧
      ∀s,reachAt n t x y F s=e*reachAt n t x y (asTone p) s-f*reachAt n t x y (asTone q) s+
        l*(t+s:ℝ):=by
  obtain ⟨e,f,l,_,_,H⟩:=J
  refine ⟨e,f,l,H,fun r=>?_⟩
  have h:((n y:ℝ)-n x)≠0:=(sub_pos.mpr (Int.cast_lt.mpr hn)).ne'
  simp only [reachAt,H,drift_eq,asTone_at]
  field_simp;ring

namespace Lane
variable (L:S.Lane z i B P Q ξ p q a b c d u w)
include L
omit [Fintype I]

theorem steepF (J:Glint p q n F): 0<F Q.e ∧ F P.f<0 ∧ (-p P.f:ℝ)*F Q.e<(p Q.e:ℝ)*(-F P.f):=by
  obtain ⟨e,f,l,he,hf,H⟩:=J
  obtain ⟨h₀,h₁,h₂⟩:=L.steep
  have p₁:0<p Q.e:=(mul_pos L.hb h₁).trans h₀
  have q₁:q Q.e<0:=L.hq.negative.1
  have q₂:0<q P.f:=by
    obtain ⟨s,t,_⟩:=L.reflect.steep
    exact (mul_pos L.hc t).trans s
  rw[H,H,L.board.horiz.1,(left_end P).2,Int.cast_zero]
  refine ⟨by linarith only [mul_pos he (Int.cast_pos.mpr p₁ : (0:ℝ)<p Q.e),
    mul_neg_of_pos_of_neg hf (show (q Q.e:ℝ)<0 by exact_mod_cast q₁)],?_,?_⟩
  · linarith only [mul_neg_of_pos_of_neg he (show (p P.f:ℝ)<0 by exact_mod_cast L.hp.negative.2),
      mul_pos hf (Int.cast_pos.mpr q₂ : (0:ℝ)<q P.f)]
  have eq:p P.f*q Q.e<p Q.e*q P.f:=by
    have e₀:=L.direct;unfold Direct at e₀
    have h:=mul_lt_mul_of_pos_left e₀ L.ha
    rw[L.link.col₁,L.link.col₁];linarith only [h]
  have eq':(p P.f:ℝ)*q Q.e<(p Q.e:ℝ)*q P.f:=by exact_mod_cast eq
  linarith only [mul_lt_mul_of_pos_left eq' hf]
end Lane

end Oda.Concrete.Smooth

