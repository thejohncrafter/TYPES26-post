module TT.SyntacticLemmas.NxtRew where

open import Relation.Binary.HeterogeneousEquality using (_≅_; refl)
open Relation.Binary.HeterogeneousEquality.≅-Reasoning
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import TT.SyntacticLemmas.GenericLemma

private
  data Data : (Γ : Ctx) → Set where
    mk : {Γ : Ctx} (σ : Ops Rew Γ) (T : Typ Γ) → Data Γ

  info : GenericLemmaInfo Data
  info .lhs (mk σ T) = wkn T ⨟ σ , T ⨟ end
  info .rhs (mk σ T) = σ ⨟ wkn (T [ σ ]) ⨟ end

  info .case-Γ-𝟙 Γ (mk σ T) =
    refl
  info .case-z-𝟙 Γ A (mk σ T) =
    refl
  info .case-s-𝟙 Γ A (mk σ T) v =
    refl
  info .case-s-te
               Γ (mk σ T) Δ A v te
               hrec-Δ hrec-A hrec-v =
    ≅-var⊎trm-inj₁ (≅-ctx-, hrec-Δ hrec-A)
                  (≅-var-s hrec-Δ hrec-A (inj-var⊎trm-inj₁ hrec-Δ hrec-v))

  module Lemmas = MkGenericLemmas Data info

nxt-rew-ctx
  : (Δ : Ctx)
  → {Γ : Ctx} (σ : Ops Rew Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → Δ [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ Δ [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]
nxt-rew-ctx Δ σ T te = Lemmas.generic-lemma-ctx (mk σ T) Δ te

nxt-rew-var
  : {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (σ : Ops Rew Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → v [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ v [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]
nxt-rew-var v σ T te =
  inj-var⊎trm-inj₁ (nxt-rew-ctx _ σ T te)
                   (Lemmas.generic-lemma-var (mk σ T) v te)

nxt-rew-typ
  : {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (σ : Ops Rew Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → A [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ A [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]
nxt-rew-typ A σ T te = Lemmas.generic-lemma-typ (mk σ T) A te

nxt-rew-trm
  : {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (σ : Ops Rew Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → t [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ t [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]
nxt-rew-trm t σ T te = Lemmas.generic-lemma-trm (mk σ T) t te

nxt-rew-var⊎trm
  : {Δ : Ctx} (x : Var Δ ⊎ Trm Δ)
  → {Γ : Ctx} (σ : Ops Rew Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → x [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ x [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]
nxt-rew-var⊎trm x σ T te = Lemmas.generic-lemma-var⊎trm (mk σ T) x te
