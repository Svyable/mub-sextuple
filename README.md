# mub-sextuple

**Territory:** Rota's basis conjecture at rank six, characteristic five, narrowed to pairwise mutually unbiased (MUB) sextuples (ProofAtlas #476).

## Exact target
Given six disjoint bases of a rank-6 matroid (first: vector case over fields of characteristic 5), decompose into six transversal bases — or exhibit a certified counterexample (matroid axioms included).

## Status labels
- **PURE (Lean core here):** char-5 degeneracy arithmetic `9-4=5=0` core in `MubSextupleCore.lean`, zero sorry, standard axioms.
- **Written/computational:** Onn `c6=199065600=2^15*3^5*5^2` recomputed, so dim-6 holds char not in {2,3,5}; two-mark identity `F=1-tr(Q1^a Q2^b) mod 5` decomposes any sextuple with a non-MUB pair in char 5; 220 structured F5 instances SAT (`check_rota.py`).
- **CLAIM (not ours):** rank-five aiXiv:2612.03914; Ercan arXiv:2612.11136 rank-query boundary K(6)=4.
- **Open:** pairwise MUB sextuples in char 5; char 2/3; arbitrary matroids. NOT SOLVED.

## Next flip
Three-mark discriminant / Ercan trace identity at n=6,p=5 closing MUB sextuples, or a structured F2/F3/F5 counterexample.

## Prior art / credit
Rota; Onn; Ercan arXiv:2612.11136. No priority claim.
