import M195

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
namespace Lane
variable (L:S.Lane z i B P Q ξ p q a b c d u w)
include L
variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A R

theorem site_formula {b:Bool} (hx:S.Zone z i b (embed x)) (f:L4→+ℤ):
    (a:ℝ)*(f x-f (X P.a)-(n x-t:ℝ)*(f (X Q.a)-f (X P.a):ℝ))=
      -(f Q.e:ℝ)*(u x-u (X P.a):ℝ)-(f P.f:ℝ)*(w x-w (X P.a):ℝ):=by
  obtain ⟨v,hv,H⟩:=L.at_site A R hx
  have e :a*(f x-f (X P.a)-(n x-t)*(f (X Q.a)-f (X P.a)))=
      -f Q.e*(u x-u (X P.a))-f P.f*(w x-w (X P.a)):=by
    rw[hv,L.link.col₁];linarith only [congrArg (a*·) (H f)]
  exact_mod_cast e

theorem dial_formula {g:Bool} (H:S.March z i g n t F x y) (f:L4→+ℤ) (l:ℝ):
    (a:ℝ)*(dial P x y f l-l*(f (X Q.a)-f (X P.a):ℝ))=
      -(f Q.e:ℝ)*dial P x y u l-(f P.f:ℝ)*dial P x y w l:=by
  have e:=L.site_formula A R H.lo.1 f
  have g:=L.site_formula A R H.hi.1 f
  have h:=(H.wid).ne'
  simp only [dial_at,drift_eq,asTone_at]
  field_simp
  linarith only [congrArg ((n y-t-l:ℝ)*·) e,congrArg ((t+l-(n x:ℝ))*·) g]
end Lane

end Oda.Concrete.Smooth

