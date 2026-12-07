# Knowledge interface evaluation

Run the deterministic evaluation after building the inventory and index.

```sh
python3 scripts/benchmark_knowledge.py
```

The [retrieval fixtures](retrieval.json) name expected scientific results
across seven disciplines. The acceptance gate requires at least nine hits
in the first five results across the thirteen questions. The historical baseline credits former spellings listed in the rename
manifest. The current index uses the official declaration names. The ordinary
lookup baseline ranks public names and statement excerpts from the
checked-in [declaration catalogue](../../FORMALIZED_DECLARATIONS.csv).
Both channels use case-insensitive terms. The baseline uses neither the
domain annotation nor editorial keywords. Results for names added after
that catalogue are included in the comparison. The report counts exact
name-to-signature round trips, unknown returned names, hits at five and
the UTF-8 bytes returned by search. Bytes are a reproducible context
measure.

The proof fixtures [ZeroBudget](ZeroBudget.lean) and
[RestartedLaw](RestartedLaw.lean) require an application and combination
of theorems. They are distinct from the instructional examples. The
suite also rejects a missing hypothesis, a direct proof hole in an
anonymous example and a declared axiom. Open issues must remain outside
the certified registry. The check calls Lean for each proof task.

These measurements evaluate deterministic retrieval and checking on a
small fixed fixture set. To compare external models, hold the questions,
proof checker, toolchain and response budget fixed, then record the
model, prompt, context, compiler outcomes and observed token usage.
