import M178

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

omit [Fintype I] in
theorem Spear.test_b (H:S.Spear z i ξ X P.b p):0<p P.e ∧ p P.f<0:=by
  have e:=H.rest P.a P.block.ab
  have f:=H.rest P.d P.block.bd.symm
  rw [P.d_eq,map_add,map_add] at f
  rw [Pane.e,map_sub] at f ⊢
  constructor <;> omega

omit [Fintype I] in
theorem Spear.test_d (H:S.Spear z i ξ X P.d p):0<p P.e ∧ 0<p P.f:=by
  have e:=H.rest P.c P.block.cd
  have f:=H.rest P.b P.block.bd
  rw[P.d_eq,map_add,map_add,Pane.e,Pane.f,map_sub,map_sub] at e f
  rw[Pane.e,Pane.f,map_sub,map_sub]
  constructor <;> omega

omit [Fintype I] in
theorem Stack.sharp (L:Stack B P Q ξ) (A:S.Team z i B N T X)
    {x y k:ℤ} (large:k≤x)
    (tests:∀h,B h=(!ξ)→N h P.e*x+N h P.f*y<k*(N h (X h)-N h (X P.a))):
    0<y ∧ y<k:=by
  obtain ⟨_,hb,_,hd⟩:=L.low
  obtain ⟨e,f⟩:=(A.spear hb).test_b
  obtain ⟨g,h⟩:=(A.spear hd).test_d
  have e₁:=tests P.b hb;rw[←map_sub,←Pane.e] at e₁
  have e₂:=tests P.d hd;rw[P.d_eq,map_add,map_add] at e₂
  constructor
  · by_contra! hn
    linarith only [e₁,mul_le_mul_of_nonneg_left large e.le,
      mul_nonneg_of_nonpos_of_nonpos f.le hn]
  by_contra! hn
  linarith only [e₂,mul_le_mul_of_nonneg_left large g.le,mul_le_mul_of_nonneg_left hn h.le]

end Oda.Concrete.Smooth

