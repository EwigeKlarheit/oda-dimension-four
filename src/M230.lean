import M229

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
namespace Road
variable (L:S.Road i B P Q ξ p q u w a b c d)
include L

omit [Fintype I] L in
theorem site_plane (A:S.Team z i B N T X) {δ:Bool} (hx:S.Zone z i δ (embed x)):
    S.row i (x-X P.a)=0:=by
  have :=(A.hit P.a).fit.1;have :=hx.level
  unfold sl at *;rw[map_sub];omega

omit [Fintype I] in
theorem fence (A:S.Team z i B N T X) (hx:S.Zone z i ξ (embed x)) (hk:0≤k) (he:n x=t-k)
    {j:α} (hj:n (X j)=t+1):
    Fence N P (k+1) (q x-q (X P.a)+k*(q (X j)-q (X P.a)))
      (u x-u (X P.a)+k*(u (X j)-u (X P.a))):=by
  have aux (l:α) (hl:B l=ξ):
      N l P.e * (u x-u (X P.a)+k*(u (X j)-u (X P.a)))+
      N l P.f * (q x-q (X P.a)+k*(q (X j)-q (X P.a)))<
      (k+1)*(N l (X l)-N l (X P.a)):=by
    have e:=L.toLines.adjust (N l) (site_plane (P:=P) A hx)
    have g:=L.toLines.adjust (N l) (A.row_diff j P.a)
    simp only [map_sub,P.block.one,he,hj] at e g
    have u₁:=(A.valid l).site (x:=x) (by rw[hl];exact hx)
    have u₂:=(A.hit j).le l
    rw[←(A.hit l).eq] at u₁ u₂
    linarith only [e,congrArg (k*·) g,u₁,mul_le_mul_of_nonneg_left u₂ hk]
  constructor
  · have h:=aux _ L.L.low.2.2.1
    rw[←map_sub (N P.c),←show P.f=X P.c-X P.a by rfl] at h
    linarith only [h]
  have h:=aux _ L.L.low.2.2.2
  rw[P.d_eq,map_add,map_add] at h
  linarith only [h]

end Road

end Oda.Concrete.Smooth

