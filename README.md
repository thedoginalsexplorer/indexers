# DogeOrd indexers

The indexers of DogeOrd, the Dogecoin indexer behind [The Doginals Explorer](https://thedoginalsexplorer.com), for Dogecoin's metaprotocols. They read a Dogecoin Core node block by block and keep the results in a local RocksDB store.

> DogeOrd is a fork of [SpookyOrd](https://github.com/tylordius/SpookyOrd). See [Fork of SpookyOrd](#fork-of-spookyord).

| Indexer | What it records |
|---|---|
| Doginals inscriptions | Every inscription: where it is now, its content type and bytes, and its number in chain order, overall and per kind (text, JSON, images and so on). |
| DRC-20 | Deploys, mints and transfers; balances per address; holders per token; activity per token. A transfer inscription carries tokens only until its first move; one spent as a fee returns them to the sender. Deploys over u64 whole tokens are invalid and tickers fold Unicode case, as in ord-dogecoin. |
| Dunes | Etchings, mints and transfers under the reference rules (a port of wonky-ord's updater and dunestone parser, with Dogecoin's constants: first Dune at block 5,084,000). Balances and UTXOs per address, holders and holder counts per dune, activity per dune. |
| TAP | Deployments, holders and activity, copied from Trac Systems' own Dogecoin TAP index through a local [tap-reader](https://github.com/Trac-Systems/tap-reader). Without a reader running it waits. |
| Dogemaps | `N.dogemap` claims, first come first served. |
| DNS names | Dogecoin Names System names (`label.namespace`), registered as plain text or as JSON, following [spec v1.3](https://github.com/jonheaven/dns). The first valid inscription of a name owns it (ranked commit-first, below), and the name moves with that inscription. Records and chosen names only count when they come from the holder at the time, which is checked against the node; records reset when the name changes hands, and a burned name pays nobody. |
| @handles | `@` handles, following the [@ handle spec v1.1](https://github.com/jonheaven/at): an inscription whose whole body is `@` and 1 to 15 characters (`a-z`, `0-9`, `_`, an emoji or a flag, mixed), or JSON `{"p":"at","op":"reg","name":…}`, whatever its content type. The first one (ranked commit-first, below) owns the handle and it moves with that inscription; later ones are missed claims. Records and the handle an address wears count only from the holder, and records reset whenever the handle changes hands; a burned handle pays nobody. Also taken, marked out of the spec (`inSpec: false`): joined emoji, skin tones and keycaps, and every other kind of character a name is written with — letters of any one script, numbers, symbols such as `₿` and punctuation — but never spaces, invisible characters, ASCII outside `a-z 0-9 _`, or a look-alike spelling of a handle the spec defines. Handles whose letters only look like `a-z` are flagged `confusable`. |
| Ðalkanes | WebAssembly smart contracts, following the [Ðalkanes spec v0.4](https://github.com/jonheaven/dalkanes), from mainnet activation (block 6,466,500). Deploys are Doginals inscriptions carrying WASM; calls are `OP_RETURN` messages starting `0xD1`, run in the interpreter the spec pins (`wasmi` 1.1.0, fuel metered, per-block budget) with the full host ABI, nested calls and exact rollback. Keeps contract storage, the host ledger, receipts, the verified sender (P2PKH input 0 signed `SIGHASH_ALL`), and version `0x02` output parcels with their holders. Canonical builds (Howl, Ash, Vigil, Quiet, Ember, Proof, Shibkane) are labelled by code hash. Each block's effects and its undo record commit together, so a reorg restores state exactly. Tested against every vector in the spec repository. |
| Ðatomicals | The Atomicals protocol ported to Dogecoin, following the [Ðatomicals spec v0.2.2](https://github.com/jonheaven/datomicals), from mainnet activation (block 6,479,550): NFTs, DARC-20 tokens (`ft`, `dft`/`dmt` with bitwork and perpetual bitwork), realms, subrealms, containers and items, `mod` state, events and seals. Reads the input-0 P2SH envelope against a commit index of recent P2SH outputs, decodes payloads in the strict CBOR profile, colours outputs by the transfer rules, and keeps holders, names with their candidates, `0xD3` payments and the block fingerprint (§13), which matches dogex from activation. Each block's effects and its undo record commit together. Tested against every vector in the spec repository, including the 14 ledger scenarios. |
| D:// (DogeFeed) | Posts, comments, quotes, edits and key links (signed JSON inscriptions) and likes, branches, follows, tips, reveals, deletes and key revocations (payments with a signed 80-byte OP_RETURN), from block 6,440,000. Every signature and payout is checked with the `dproto` crate; invalid records are kept with the reason. A standalone version is at [thedoginalsexplorer/dogefeed-indexer](https://github.com/thedoginalsexplorer/dogefeed-indexer). |

**Ranking (DNS §5.7, @handles v1.1): commit-first.** A register whose reveal spends a bound [committed envelope](https://github.com/jonheaven/dmaps/blob/main/docs/committed-envelope.md) ranks by its commit's position, if the commit is at most 30 blocks before the reveal; any other register ranks by its reveal's position. A later register with an earlier rank takes the name or handle while the holder is less than 30 blocks deep; after that the holder is `final`. A JSON register that claims bitwork (a hex prefix of its txid, optional `.N`) and doesn't meet it is void. The API shows `status` (pending or final) and the rank.

The DNS index reads inscriptions in the numbered order, so it starts once inscription numbering has caught up.

### One-off rebuilds

Some fixes need history replayed. Each runs once in the background, then marks itself done in the store:

| Task | What it does |
|---|---|
| DRC-20 replay | Rebuilds every DRC-20 balance from block 4,600,000 in memory, then swaps it in at the tip. Until then the earlier balances stay in place. It saves its place on a clean stop and resumes. |
| Dune replay | Rebuilds Dunes from block 5,084,000 and swaps them in at the tip. It refuses to swap if any dune fails held + burned = premine + minted. Live indexing skips Dunes until it is done. |
| Inscription repair | Recovers inscriptions an older reveal-chain rule lost. |
| Renumber | Runs only when a plan is in the data directory, to match ord-dogecoin's numbering. |
## Requirements

- A Dogecoin Core node with `server=1`, `txindex=1` and RPC enabled. It must be fully synced.
- Rust 1.85 or newer (the crates use the 2024 edition).
- A C++ toolchain and Clang, which the `rocksdb` crate needs to build.
- Plenty of disk space, more so with inscription content kept (`DOGEORD_CONTENT_STORE=full`).

## Run

```bash
cargo build --release
DOGEORD_RPC_URL=http://127.0.0.1:22555 \
DOGEORD_RPC_USER=your_rpc_user \
DOGEORD_RPC_PASSWORD=your_rpc_password \
DOGEORD_DATA_DIR=./data \
./target/release/doginals-indexer
```

Ctrl-C stops it after the current block and flushes the index (it waits up to two minutes). It resumes where it left off. To skip the weeks a first sync takes, start from a [bootstrap](#bootstrap-start-from-a-finished-index).

| Setting | Default | Meaning |
|---|---|---|
| `DOGEORD_RPC_URL` | from `dogecoin.conf`, else `http://127.0.0.1:22555` | Node RPC address |
| `DOGEORD_RPC_USER`, `DOGEORD_RPC_PASSWORD` | from `dogecoin.conf` | Node RPC login |
| `DOGEORD_DOGECOIN_CONF` | the node's usual location | Where to read `dogecoin.conf` |
| `DOGEORD_RPC_CONCURRENCY` | `4` | Parallel RPC requests |
| `DOGEORD_DATA_DIR` | `./data` | Where the index is written |
| `DOGEORD_FIRST_INSCRIPTION_HEIGHT` | `4600000` | First block read for inscriptions |
| `DOGEORD_FIRST_DUNE_HEIGHT` | `5084000` | First block read for Dunes |
| `DOGEORD_STOP_HEIGHT` | none | Stop at this height (for tests) |
| `DOGEORD_CONTENT_STORE` | `full` | `full` keeps inscription bytes |
| `DOGEORD_FLUSH_INTERVAL` | `64` | Blocks between flushes to disk |
| `DOGEORD_TAP_READER_URL` | `http://localhost:5099` | Where to read TAP from (a running tap-reader) |

Each setting also works with the old `SPOOKY_` prefix from SpookyOrd. An index SpookyOrd made (`spookyord.rocksdb`) is used where it is.

Set `RUST_LOG` (for example `RUST_LOG=info`) to change how much is logged.

## Bootstrap: start from a finished index

A full index takes weeks: the main sync, then the DRC-20, Dune and numbering passes. A bootstrap is a finished index at some block, packed for download. Apply it, start the indexer, and it carries on from the next block. Only the RocksDB store is in a bootstrap, nothing else from the data directory.

### Using one

```bash
# 1. download every part (resumes if interrupted, checks each SHA-256)
./target/release/doginals-indexer bootstrap download https://example.com/bootstrap/ ./bootstrap

# 2. check it against your node and unpack it (DOGEORD_DATA_DIR must not hold an index yet)
DOGEORD_DATA_DIR=./data ./target/release/doginals-indexer bootstrap apply ./bootstrap

# 3. carry on indexing from the next block
DOGEORD_DATA_DIR=./data ./target/release/doginals-indexer
```

`apply` asks your node for the bootstrap's last block and refuses if the hash differs. It checks every part's hash as it unpacks, and reads the unpacked index back to confirm where it ends. If your node is still syncing below that block, it can't confirm the hash yet and says so. Let the node sync past it before starting the indexer. `apply` also takes the web address directly and streams the parts without storing them. That needs less disk, but an interrupted download starts over. `bootstrap verify ./bootstrap` re-checks downloaded parts.

You need room for the unpacked index (`unpacked_bytes` in `bootstrap.json`), plus the parts if you download them first.

### Making one

```bash
# 1. a consistent copy of the index, ending at a block
DOGEORD_DATA_DIR=./data ./target/release/doginals-indexer bootstrap snapshot /big/disk/snap

# 2. compress it into parts (default 1900 MiB each) plus bootstrap.json
./target/release/doginals-indexer bootstrap pack /big/disk/snap /big/disk/bootstrap

# 3. upload everything in /big/disk/bootstrap to one folder on a web host; delete /big/disk/snap
```

If an indexer is running on that data directory, `snapshot` asks it for the copy: the indexer takes it between two blocks, right after a flush, so it never stops. Put the snapshot on the same drive as the index. RocksDB then hard-links the table files, which takes seconds; on another drive it copies them, and indexing waits until that's done. Delete the snapshot once packed: its hard links keep old table files on disk after the live index compacts them away.

`bootstrap.json` records the chain, the last block's height and hash, which one-off passes are done (so they don't run again), the unpacked size, and each part's name, size and SHA-256. Parts are numbered pieces of one zstd-compressed tar stream (`--part-mb` and `--level` change the size and compression level).

### Rolling back

To take the index back to an earlier height, write that height to a file named `rollback-to` in the data directory and start the indexer. It undoes every later block through its undo log, as for a reorg, re-indexes them and deletes the file. It refuses if a block in that range has no undo log.

## Use as a library

`crates/indexer` (`dogeord-indexer`) has the indexing tasks and the read functions, for example `get_inscription`, `list_inscriptions`, `list_drc20_holdings`, `list_dune_holdings`, `get_dogemap`, `dns_get`, `dns_list`, `handles_list`, `handles_of`, `dalkanes::dalk_contract`, `dalk_calls`, `dalk_holders` and `dalk_address`, and `datomicals::datom_atom`, `datom_list`, `datom_holders` and `datom_address`. Each takes the same `Config` (`crates/core`) and reads the store the indexer writes.

## Tests

```bash
cargo test --workspace
```

One test follows real inscriptions through a live node and is skipped by default. To run it, set `DOGEORD_DOGECOIN_CONF` and `DNS_TRACE` (the format is in the test's comment in `crates/indexer/src/dns.rs`), then run `cargo test --workspace -- --ignored`.

## Fork of SpookyOrd

DogeOrd is a fork of [SpookyOrd](https://github.com/tylordius/SpookyOrd), split off and renamed in November 2026. These crates started as SpookyOrd's `spookyord-core` and `spookyord-indexer`.

## License

MIT, as SpookyOrd is. See [LICENSE](LICENSE).
