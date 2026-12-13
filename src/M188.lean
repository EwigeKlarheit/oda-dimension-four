import M187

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


def strides (A:Set L4) (U:Tone) (r:ℝ):Set (L4×L4):=Below A U r ×ˢ Above A U r

def grade (U G:Tone) (x:L4×L4):ℝ:=(G x.2-G x.1)/(U x.2-U x.1)

theorem stride_extrema (H:Rise A U r) (G:Tone):
    (∃p∈strides A U r, ∀q∈strides A U r,grade U G q≤grade U G p) ∧
    (∃p∈strides A U r, ∀q∈strides A U r,grade U G p≤grade U G q):=by
  have hf:(strides A U r).Finite:=
    (H.fin.subset (show Below A U r⊆A from fun _ h=>h.1)).prod
      (H.fin.subset (show Above A U r⊆A from fun _ h=>h.1))
  have hn:(strides A U r).Nonempty:=H.bot.prod H.top
  obtain ⟨x,hx,e⟩:=Finset.exists_max_image hf.toFinset (grade U G)
    (by simpa using hn)
  obtain ⟨y,hy,f⟩:=Finset.exists_min_image hf.toFinset (grade U G)
    (by simpa using hn)
  simp only [Set.Finite.mem_toFinset] at hx hy e f
  exact ⟨⟨x,hx,e⟩,y,hy,f⟩

theorem stride_compare (H:Rise A U r) (K:Rise E U s) (G:Tone):
    (∃a∈strides A U r,∃b∈strides E U s,grade U G b≤grade U G a) ∨
    (∃W:Tone, Orders A U r W ∧ Orders E U s (-W)):=by
  obtain ⟨a,ha,h₁⟩:=(stride_extrema H G).1
  obtain ⟨b,hb,h₂⟩:=(stride_extrema K G).2
  rcases le_or_gt (grade U G b) (grade U G a) with h|h
  · exact .inl ⟨a,ha,b,hb,h⟩
  obtain ⟨θ,hθ,kθ⟩:=exists_between h
  refine .inr ⟨tip (-G) U θ,?_,?_⟩
  · intro x hx y hy
    have ht:(G x-G y)/(U x-U y)<θ:=(h₁ (y,x) ⟨hy,hx⟩).trans_lt hθ
    have e:=(div_lt_iff₀ (sub_pos.mpr (hy.2.trans_lt hx.2))).mp ht
    simp only [tip_at,AddMonoidHom.neg_apply];linarith only [e]
  intro x hx y hy
  have ht:θ<(G x-G y)/(U x-U y):=kθ.trans_le (h₂ (y,x) ⟨hy,hx⟩)
  have e:=(lt_div_iff₀ (sub_pos.mpr (hy.2.trans_lt hx.2))).mp ht
  simp only [tip_at,AddMonoidHom.neg_apply];linarith only [e]

end Oda.Concrete.Smooth

