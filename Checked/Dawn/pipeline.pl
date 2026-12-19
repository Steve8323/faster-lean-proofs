#!/usr/bin/perl
# Run from a fresh build directory. Start one stock Lean process before
# loading the generator. Lean 4.36 reads stdin to EOF before loading --setup.
use strict;
use warnings;

my ($mode, $root, $goal, @defs) = @ARGV;
die "usage: pipeline.pl direct|cold ROOT GOALS DEFS...\n"
    unless @defs && $mode =~ /\A(?:direct|cold)\z/ && length($root);
(my $dir = $0) =~ s{[^/]+$}{};
$dir = "./$dir" unless $dir =~ m{^/};
my $generator = "${dir}emit.pl";

opendir my $cwd, '.' or die "open build directory: $!\n";
die "expected an empty directory\n" if grep { !/^\.\.?\z/ } readdir $cwd;
closedir $cwd or die "close build directory: $!\n";

# List form avoids a shell. Closing this pipe waits for the exact child.
open my $lean, '|-', "$root/bin/lean", '-M4800', '-j1',
    '-DElab.async=false', '-Dlinter.all=false', '--stdin',
    '--setup=Proof.setup.json', '-o', 'Proof.olean', 'Proof.lean'
    or die "start Lean: $!\n";
$SIG{PIPE} = 'IGNORE';  # Report a failed write and still reap Lean.

my $sent = eval {
    require $generator;
    my $text = prepare_module($mode, $goal, @defs);
    die "missing generated module\n" unless $text =~ /\Amodule\nprelude\n/;
    my $setup = $text =~ /^import all Init\./m
        ? setup($root, $text)
        : '{"name":"Proof","isModule":true,"importArts":{},"plugins":[],"dynlibs":[],"options":{}}';
    write_file('Proof.lean', $text);
    write_file('Proof.setup.json', $setup);
    binmode $lean, ':raw' or die "Lean stdin: $!\n";
    print $lean $text or die "write Lean stdin: $!\n";
    1;
};
my $err = $@;
my $closed = close $lean;
my $status = $?;
my $lean_rc = $status == -1 ? 1 : ($status & 127) ? 128 + ($status & 127) : $status >> 8;
warn $err unless $sent;
warn "Lean exited $lean_rc\n" if $lean_rc;
warn "close Lean stdin: $!\n" unless $closed || $lean_rc;
exit $lean_rc if $lean_rc;
exit 1 unless $sent && $closed;
for my $ext (qw(lean setup.json olean olean.private olean.server ir ir.sig)) {
    die "missing or empty Proof.$ext\n" unless -f "Proof.$ext" && -s _;
}
