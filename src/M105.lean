import M104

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

theorem Summit.side (H:Summit A (directed b Q) x)
    (R:Rise A U r) (O:Orders A U r Q):SignedAt U r b x:=by
  cases b
  · obtain ⟨y,hy⟩:=R.bot
    have he:(-Q) y≤(-Q) x:=H.2 _ hy.1
    rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,neg_le_neg_iff] at he
    exact O.keep_bot hy H.1 he
  obtain ⟨y,hy⟩:=R.top
  exact O.keep_top hy H.1 (H.2 _ hy.1)

theorem Swing.rise (D:Swing A U r F b) (h:A.Finite) : Rise A U r:=
  ⟨h,⟨_,D.high.1,D.up⟩,⟨_,D.low.1,D.cut⟩⟩

theorem RailEnd.of_high (D:∀b,Swing A U r F b) (J:Swing E U s F' l)
    (h:A.Finite) (O:Orders A U r (-F'))
    (hp:Summit A (directed l J.forward) p) (hf:p+J.step∈A):
    RailEnd D J p:=by
  have hf':Summit A (directed l J.forward) (p+J.step):=by
    refine ⟨hf,fun y hy=>(hp.2 _ hy).trans_eq ?_⟩
    rw [map_add]
    unfold directed;split <;> simp[J.sideeq]
  exact ⟨hp.1,hf,hp.side ((D l).rise h) (J.orders O),hf'.side ((D l).rise h) (J.orders O),
    fun b=>hp.2 _ (D b).isTip.1⟩

end Oda.Concrete.Smooth

