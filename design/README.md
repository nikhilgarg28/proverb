# Design records

New language changes use [numbered RFCs](rfcs/README.md), their template,
rule/example tables and automated provenance checks. The records below
predate that process; their paths, statuses and existing decisions remain
valid. A substantive revision proceeds through an RFC linking the record.

A design record states a proposal and the reasons for the decision made on
it. The specification says what the language is; the record says why.

Each record begins with a status line after its title:

| Status | Meaning |
|---|---|
| `proposed` | Under discussion. Nothing in it binds |
| `accepted` | Decided by the owner. Its rules are in the specification |
| `parked` | Set aside; the need is recorded in an [issue](../issues/README.md) |
| `superseded` | Replaced; the record says by what. Kept for its reasoning |
| `study` | Background that proposes nothing |

A record that adds or changes rules lists them in a `## Rules` table: the
rule's identifier and one line on what it says. Rules that predate this
convention belong to the initial design and have no record;
[DECISIONS.md](../DECISIONS.md) gives the reason for each choice in it.

Only the owner accepts a record. Write new ones as `proposed`.

[TRUST.md](TRUST.md) is the trust model: what must be believed for a
checked program to mean what it says. It changes only with an accepted
record.
