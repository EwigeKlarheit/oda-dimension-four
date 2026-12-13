import M185

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {U V₁ V₂ W₁ W₂ Q F G : Tone} {r s l : ℝ} {A E : Set L4}

variable {a b c d e f g p q z : L4} {m:ℤ}

variable {F' : Tone} {b l : Bool}

variable {g:I} {v₁ v₂:V} {c d a n:ℤ}


namespace Triangle
variable (Y:S.Triangle v v₁ v₂ i k g h j 1 0 c)
include Y

variable (H:Rise (S.plank i j 0 0) U r) (K:Rise (S.plank i j 1 0) U s)
    (O:Orders (S.plank i j 0 0) U r F) (P:Orders (S.plank i j 1 0) U s (-F))
include H K O P


theorem coincidence (R:S.Outside z i): Dovetail (S.shelf i j 0) (S.shelf i j 1) U r s:=by
  by_contra N
  obtain ⟨w,l,n,u,m,δ,C⟩:=Y.frame.shelter
  obtain ⟨_,_,Y'⟩:=C.other Y
  have hc:=Y.pressure R
  have hg (t:ℤ) (ht:t=0 ∨ t=1) :
      Pillar (S.shelf i j 1) U s (S.scion v i j k t) (S.step v h) (n+u+m+δ*t):=by
    obtain ⟨h₀,h₁⟩:=C.column Y (t:=t) (by omega) (by omega)
    refine ⟨h₀,h₁,?_⟩
    rw[←C.scions]
    exact fun h=>C.poles Y K ((Y.scion_quiet H K O P N hc ht).trans
      (h.trans (Y'.scion_quiet H K O P N hc ht).symm))
  apply (Y.jump_floor H K O P).not_ge
  apply le_of_lt
  refine (hg 0 (.inl rfl)).tilt (hg 1 (.inr rfl)) (by simp[scion]) ?_
  intro q hq e
  by_contra hn
  exact N ⟨_,_,_,.inl Y.near_pair.1,.inl Y.near_pair.2,hq,e,Y.toggled_floor H K O P,hn⟩

end Triangle

theorem Flank.coincidence (M:S.Flank i j) (R:S.Outside z i)
    (H:Rise (S.plank i j 0 0) U r) (K:Rise (S.plank i j 1 0) U s)
    (O:Orders (S.plank i j 0 0) U r F) (P:Orders (S.plank i j 1 0) U s (-F)):
    Dovetail (S.shelf i j 0) (S.shelf i j 1) U r s:=by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,Y⟩:=M.fold H K O P
  exact Y.coincidence H K O P R

end Oda.Concrete.Smooth

