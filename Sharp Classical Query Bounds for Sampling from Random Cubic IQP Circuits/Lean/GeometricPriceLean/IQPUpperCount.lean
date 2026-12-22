import GeometricPriceLean.IQPFiberSupport

/-! A list of all families on at most k sites is small. Encode the
support in k slots and record a subset of ordered triples of slots. -/
noncomputable section
namespace GP.Upper
open GP.Cubic GP.FiberRows Finset
open scoped Classical

variable {m k : ℕ}

abbrev Reach (m k : ℕ) :=
  {T : Finset (Triple m) // (T.biUnion Subtype.val).card ≤ k}

private theorem slots (hm : 0 < m) (T : Reach m k) :
    ∃ x : Fin k → Fin m, ∀ e ∈ T.val, ∀ i ∈ e.val, ∃ j, x j = i := by
  let A := T.val.biUnion Subtype.val
  let u : A → Fin k := fun i => Fin.castLE T.property (A.equivFin i)
  have hi : Function.Injective u := by
    intro i j he
    apply A.equivFin.injective
    apply Fin.ext
    have hv := congrArg Fin.val he
    exact hv
  let d : Fin k → Fin m := fun _ => ⟨0,hm⟩
  refine ⟨Function.extend u Subtype.val d,?_⟩
  intro e he i h
  let a : A := ⟨i,mem_biUnion.mpr ⟨e,he,h⟩⟩
  exact ⟨u a,hi.extend_apply Subtype.val d a⟩

abbrev Three (k : ℕ) := Fin k × Fin k × Fin k

def decode (x : Fin k → Fin m) (u : Three k) : Finset (Fin m) :=
  {x u.1, x u.2.1, x u.2.2}

def code (x : Fin k → Fin m) (T : Finset (Triple m)) : Finset (Three k) :=
  univ.filter (fun u => ∃ e ∈ T, decode x u = e.val)

private theorem encode_exact (T : Reach m k) (x : Fin k → Fin m)
    (hx : ∀ e ∈ T.val, ∀ i ∈ e.val, ∃ j, x j = i) (e : Triple m) :
    e ∈ T.val ↔ ∃ u ∈ code x T.val, decode x u = e.val := by
  constructor
  · intro he
    obtain ⟨a,b,c,_,_,_,h⟩ := card_eq_three.mp e.property
    obtain ⟨i,hi⟩ := hx e he a (by rw [h]; simp)
    obtain ⟨j,hj⟩ := hx e he b (by rw [h]; simp)
    obtain ⟨l,hl⟩ := hx e he c (by rw [h]; simp)
    have hu : decode x (i,j,l) = e.val := by simp only [decode,hi,hj,hl,h]
    exact ⟨(i,j,l),mem_filter.mpr ⟨mem_univ _,e,he,hu⟩,hu⟩
  · rintro ⟨u,hu,he⟩
    obtain ⟨e',he',h⟩ := (mem_filter.mp hu).2
    exact (Subtype.ext (h.symm.trans he) : e' = e) ▸ he'

theorem count_reach (hm : 0 < m) :
    Fintype.card (Reach m k) ≤ m^k * 2^(k^3) := by
  choose x hx using (slots (k:=k) hm)
  let f : Reach m k → (Fin k → Fin m) × Finset (Three k) :=
    fun T => (x T,code (x T) T.val)
  have hf : Function.Injective f := by
    intro T V he
    have h₁ : x T = x V := congrArg Prod.fst he
    have h₂ : code (x T) T.val = code (x V) V.val := congrArg Prod.snd he
    apply Subtype.ext
    ext e
    rw [encode_exact T _ (hx T),encode_exact V _ (hx V),h₂,h₁]
  refine (Fintype.card_le_of_injective f hf).trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_finset, Three, Fintype.card_fin]
  rw [show k * (k*k) = k^3 by ring]

end GP.Upper
