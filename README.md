# Reachability After Two Vertex Failures in DAGs and Reducible Flowgraphs

This Lean 4 package formalizes Theorem 1.1 of Paper B v1.4. Fixed resident word-RAM instruction banks build an index in
`O((n+m) log(n+2))` operations using `O(n+m)` peak words and retains
`O(n)` words. Preparation, code storage and serialization are charged.
The query reads the retained index and answers
any original target after at most two vertex failures in `O(1)` operations.
[Paper B v1.4](https://doi.org/10.5281/zenodo.24500102)

The selected declaration is `PaperB.Palomar.twoFailureOracleV14`.
[The challenge](PalomarChallengeV14.lean) states the contract.
[The solution](PalomarSolutionV14.lean) supplies the verified bytecode.

~~~sh
lake build PalomarSolutionV14
lake comparator
~~~

The Lean code is distributed under [Apache-2.0](LICENSE).
